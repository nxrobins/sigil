//! Cross-module function call resolution, extracted from `mod.rs` in
//! structural extraction PR 13.
//!
//! ONE resolver walks a parsed `crate::ast::Path` callee through the
//! workspace's function signature index AND the per-module generic registry,
//! producing a `CallResolution` verdict that the caller emits as a typed call,
//! a monomorphization request, a diagnostic, or both:
//!
//!   * `resolve_call` — entry point. Dispatches on segment count.
//!   * single segment `foo(args)`: the current module's own item first (a
//!     non-generic sig or a generic definition — the two kinds never share a
//!     name inside one module, N002), then `resolve_single_segment_in_use_scope`,
//!     which walks the current module's `use` aliases looking for a `pub` item
//!     of EITHER kind in any `use`'d module. Two candidate modules, whatever the
//!     kinds, are Ambiguous (N008).
//!   * qualified `module::foo(args)` / `sigil::module::foo(args)`:
//!     `cross_module_lookup`, a direct lookup in that module's sigs and generics
//!     with private (T155) and cross-ring (R004) gating.
//!
//! LG-1 (`docs/specs/lexical-generics.md`): a generic free fn is resolved by
//! exactly this walk with exactly these gates. It used to be looked up by bare
//! name in a program-wide table AFTER this resolver had given up, which made
//! every generic callable from every module, private or not, across rings, and
//! let a `use`'d non-generic shadow the caller's own generic (SR-019; KNOWN_GAPS
//! "Generic functions resolve by bare name across modules"). One walk for both
//! kinds is what makes the generic verdict the non-generic verdict by
//! construction rather than by two resolvers agreeing on precedence.
//!
//! All five variants of `CallResolution` carry the diagnostic context needed to
//! produce the right error at the call site — Private/CrossRing/Ambiguous
//! attach module/name/candidate info; `FoundMono` wraps the resolved
//! `FunctionSig` by reference so the caller threads it directly into the call
//! checker without re-lookup, and `FoundGeneric` wraps the definition by
//! reference into the type universe for Fallback 1 to monomorphize.
//!
//! Pure data + lookup. No Z3 calls, no I/O, no global state.

use super::{FunctionSig, MonomorphTracker, TypeUniverse};

/// Result of a call resolution.
///
/// Distinguishes "found and callable" (a non-generic function, or a generic one
/// to monomorphize) from "found but private", "found but cross-ring", and
/// "ambiguous across multiple `use`'d modules". Each non-found variant carries
/// diagnostic context so the caller can emit a precise message.
///
/// Two lifetimes: `'s` borrows the signature index (the current module's sigs
/// or the tracker's workspace index), `'u` borrows the type universe. A caller
/// that must drop the tracker borrow before mutating it (the argument loop in
/// `calls.rs`) copies the `'u` references out and lets the `'s` ones end.
pub(super) enum CallResolution<'s, 'u> {
    /// A non-generic function: its signature.
    FoundMono(&'s FunctionSig),
    /// A generic function: the module that defines it (as the registry spells
    /// it) and its definition, for monomorphization in the DEFINER's scope
    /// (LG-2).
    FoundGeneric {
        definer: &'u str,
        def: &'u crate::ast::FnDef,
    },
    Private {
        module: String,
        name: String,
    },
    CrossRing {
        module: String,
        name: String,
        callee_ring: crate::ast::Ring,
    },
    /// N008: a single-segment fn name resolves to a `pub` item in 2+ `use`'d
    /// modules, of either kind. Caller emits N008 with the candidate list.
    Ambiguous {
        name: String,
        candidates: Vec<String>, // module names where the symbol is pub
    },
}

/// A function item of either kind, found in one module, before the visibility
/// and ring gates have run on it.
enum FoundItem<'s, 'u> {
    Mono(&'s FunctionSig),
    Generic(&'u str, &'u crate::ast::FnDef),
}

impl<'s, 'u> FoundItem<'s, 'u> {
    fn visibility(&self) -> crate::ast::Visibility {
        match self {
            FoundItem::Mono(sig) => sig.visibility,
            FoundItem::Generic(_, def) => def.visibility,
        }
    }

    fn into_resolution(self) -> CallResolution<'s, 'u> {
        match self {
            FoundItem::Mono(sig) => CallResolution::FoundMono(sig),
            FoundItem::Generic(definer, def) => CallResolution::FoundGeneric { definer, def },
        }
    }
}

/// The item called `name` that `module` defines, of either kind: its non-generic
/// sig (`sigs`, that module's entry of the signature index, when the module has
/// one) or its generic definition. A non-generic wins when both exist, which
/// cannot happen for a module that passed name resolution (N002); the order is
/// stated so the choice is a decision, not an accident.
fn item_in_module<'s, 'u>(
    module: &str,
    name: &str,
    sigs: Option<&'s std::collections::BTreeMap<String, FunctionSig>>,
    universe: &'u TypeUniverse,
) -> Option<FoundItem<'s, 'u>> {
    if let Some(sig) = sigs.and_then(|sigs| sigs.get(name)) {
        return Some(FoundItem::Mono(sig));
    }
    universe
        .generic_fn(module, name)
        .map(|(definer, def)| FoundItem::Generic(definer, def))
}

/// The cross-ring gate (R004): a callee in `module` is reachable only from the
/// ring `module` is in. An unregistered module defaults to reachable (every AST
/// module registers its ring, so this is unreachable by construction and names
/// its fail-open direction here rather than hiding it).
fn ring_gate(
    module: &str,
    name: &str,
    tracker: &MonomorphTracker,
) -> Option<CallResolution<'static, 'static>> {
    let callee_ring = tracker.module_rings.get(module).copied()?;
    if callee_ring == tracker.current_module_ring {
        return None;
    }
    Some(CallResolution::CrossRing {
        module: module.to_owned(),
        name: name.to_owned(),
        callee_ring,
    })
}

/// PR C2 / CF-C1: verdict for a global (cross-module) impl-member lookup
/// `Type::name`, used when the current module has no local definition. OWNS the
/// resolved `FunctionSig` (the scan's `&MonomorphTracker` borrow must end before
/// the caller takes `&mut tracker` for monomorphization).
///
/// `Found` carries a `FunctionSig` (grown by PR-2b's `param_mutability`). This is
/// a TRANSIENT verdict — returned and matched immediately, never stored in bulk —
/// so the `large_enum_variant` size delta is irrelevant, and boxing would ripple
/// to all four match sites for no benefit.
#[allow(clippy::large_enum_variant)]
pub(super) enum GlobalImplVerdict {
    /// Exactly one sibling module defines `Type::name`.
    Found(FunctionSig),
    /// Two or more sibling modules define it — caller emits T244 with the list.
    Ambiguous(Vec<String>),
    /// No sibling module defines it.
    None,
}

/// PR C2 / CF-C1: resolve an impl member `Type::method` across sibling modules.
///
/// Scans every module OTHER than `current_module` in sorted `workspace_sigs`
/// order (deterministic) for the `"Type::method"` key, honoring the same-ring
/// rule (R004) like `cross_module_lookup`. The current module is never scanned
/// here — the caller consults it first, so a local impl always wins. Returns a
/// hard `Ambiguous` when ≥2 sibling modules define the key (never
/// first-match-wins). Impl methods register `Public` unconditionally, so there
/// is no T155 visibility gate to apply.
pub(super) fn resolve_impl_member_global(
    key: &str,
    current_module: &str,
    tracker: &MonomorphTracker,
) -> GlobalImplVerdict {
    let mut hits: Vec<FunctionSig> = tracker
        .workspace_sigs
        .iter()
        .filter(|(module, _)| module.as_str() != current_module)
        // R004: only siblings in the same ring are reachable; an unregistered
        // module defaults to reachable (matches `cross_module_lookup`).
        .filter(|(module, _)| {
            tracker
                .module_rings
                .get(module.as_str())
                .copied()
                .is_none_or(|ring| ring == tracker.current_module_ring)
        })
        .filter_map(|(_, sigs)| sigs.get(key).cloned())
        .collect();
    match hits.len() {
        0 => GlobalImplVerdict::None,
        1 => GlobalImplVerdict::Found(hits.pop().expect("len == 1")),
        _ => GlobalImplVerdict::Ambiguous(hits.iter().map(|s| s.module.clone()).collect()),
    }
}

/// Resolve a call's callee path in `module_name`'s scope. `function_sigs` is
/// that module's own entry of the signature index (the body checker already
/// holds a copy); `universe` holds every module's generics.
pub(super) fn resolve_call<'s, 'u>(
    callee: &crate::ast::Path,
    module_name: &str,
    function_sigs: &'s std::collections::BTreeMap<String, FunctionSig>,
    universe: &'u TypeUniverse,
    tracker: &'s MonomorphTracker,
) -> Option<CallResolution<'s, 'u>> {
    match callee.segments.as_slice() {
        // Single-segment: same-module first, EITHER kind; fall back to `use`'d
        // modules on no-match. Multiple matches across use'd modules → N008.
        [name] => match item_in_module(module_name, name, Some(function_sigs), universe) {
            Some(item) => Some(item.into_resolution()),
            None => resolve_single_segment_in_use_scope(name, universe, tracker),
        },
        // Two-segment: self-ref (either kind, `own::f` spells the same item
        // as `f`) OR `use`-imported alias OR fully-qualified `<crate>::<module>`
        // (treated as module-only since we have one crate today; resolver below
        // handles three-segment paths with a leading `sigil::`).
        [module, name] if module == module_name => {
            item_in_module(module_name, name, Some(function_sigs), universe)
                .map(FoundItem::into_resolution)
        }
        [module, name] => {
            // Try use-scope first.
            if tracker.current_use_scope.lookup(module).is_some()
                || tracker.workspace_sigs.contains_key(module.as_str())
            {
                cross_module_lookup(module, name, universe, tracker)
            } else {
                None
            }
        }
        // Three-segment: `<crate>::<module>::<fn>`. We accept any crate
        // name for forward compatibility, but today there's only one.
        [_crate, module, name] => cross_module_lookup(module, name, universe, tracker),
        _ => None,
    }
}

/// Resolve a single-segment fn name across `use`'d modules. If exactly one
/// use'd module exposes a `pub` item of this name — a non-generic sig or a
/// generic definition — return it (after the ring gate). If several modules
/// do, return Ambiguous (N008): kinds do not disambiguate. Zero matches → None
/// (caller falls through to the variant / closure-local / T062 path).
fn resolve_single_segment_in_use_scope<'s, 'u>(
    name: &str,
    universe: &'u TypeUniverse,
    tracker: &'s MonomorphTracker,
) -> Option<CallResolution<'s, 'u>> {
    // Keyed by target module so two aliases of one module count once, and so
    // the candidate order is the module-name order (I29: `aliases` is a
    // HashMap, whose iteration order must never reach a diagnostic).
    let mut candidates: std::collections::BTreeMap<&str, FoundItem<'s, 'u>> =
        std::collections::BTreeMap::new();
    for target_module in tracker.current_use_scope.aliases.values() {
        let sigs = tracker.workspace_sigs.get(target_module.as_str());
        if let Some(item) = item_in_module(target_module, name, sigs, universe)
            && matches!(item.visibility(), crate::ast::Visibility::Public)
        {
            candidates.insert(target_module.as_str(), item);
        }
    }
    match candidates.len() {
        0 => None,
        1 => {
            let (module, item) = candidates
                .into_iter()
                .next()
                .expect("len == 1: the single candidate exists");
            // Honor cross-ring rejection here too — a use'd module in a
            // different ring is not silently callable just because the
            // name happened to match.
            if let Some(cross_ring) = ring_gate(module, name, tracker) {
                return Some(cross_ring);
            }
            Some(item.into_resolution())
        }
        _ => Some(CallResolution::Ambiguous {
            name: name.to_owned(),
            candidates: candidates.keys().map(|m| (*m).to_owned()).collect(),
        }),
    }
}

fn cross_module_lookup<'s, 'u>(
    module: &str,
    name: &str,
    universe: &'u TypeUniverse,
    tracker: &'s MonomorphTracker,
) -> Option<CallResolution<'s, 'u>> {
    let sigs = tracker.workspace_sigs.get(module);
    let item = item_in_module(module, name, sigs, universe)?;

    // Visibility check (T155).
    if matches!(item.visibility(), crate::ast::Visibility::Private) {
        return Some(CallResolution::Private {
            module: module.to_owned(),
            name: name.to_owned(),
        });
    }

    // Cross-ring check (R004): caller and callee must be in the same ring.
    // Tools using FFI-backed stdlib must declare `#[ring(outer)] #[trusted]`.
    if let Some(cross_ring) = ring_gate(module, name, tracker) {
        return Some(cross_ring);
    }

    Some(item.into_resolution())
}
