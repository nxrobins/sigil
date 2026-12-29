"""Verify the 5 task YAML specs parse, validate, and reference real source files."""

from __future__ import annotations

import re
from pathlib import Path

import pytest

from sigil_bench.config import find_repo_root
from sigil_bench.tasks import Difficulty, TaskSpec, load_tasks


@pytest.fixture(scope="module")
def repo_root() -> Path:
    return find_repo_root()


@pytest.fixture(scope="module")
def tasks_dir(repo_root: Path) -> Path:
    return repo_root / "bench" / "tasks"


@pytest.fixture(scope="module")
def specs(tasks_dir: Path) -> list[TaskSpec]:
    return load_tasks(tasks_dir)


def test_loads_all_specs(specs):
    # The corpus was expanded to 24 tasks spanning compute / string / file-cap /
    # HTTP-effect / @Secret-taint for the agentic convergence experiment.
    # Update this list if you add another task.
    ids = sorted(s.id for s in specs)
    assert ids == [
        "task001_echo",
        "task002_reverse",
        "task004_uppercase",
        "task011_palindrome",
        "task015_ascii_sum",
        "task020_rot13",
        "task021_fibonacci",
        "task023_dec_to_hex",
        "task026_read_file",
        "task028_count_lines",
        "task029_count_lines_via_stdlib",
        "task032_sha256_hex",
        "task045_http_size_via_stdlib",
        "task061_json_field",
        "task085_eval_add_sub",
        "task101_secret_length",
        "task103_secret_mask",
        "task105_secret_xor_hex",
        "task121_secret_rot13",
        "task127_fs_sort_lines",
        "task129_fs_grep_error",
        "task151_http_size",
        "task152_http_lines",
        "task154_http_wc",
    ]


def test_source_paths_resolve(specs, repo_root):
    for spec in specs:
        path = spec.resolve_source(repo_root)
        assert path.is_file(), f"missing reference for {spec.id}: {path}"


def test_signatures_match_source_first_line(specs, repo_root):
    """Sanity: the spec's signature matches the actual source file's tool_main."""
    for spec in specs:
        src = spec.resolve_source(repo_root).read_text(encoding="utf-8")
        # The signature in the spec must appear verbatim in the source.
        assert spec.signature in src, (
            f"{spec.id}: signature mismatch.\n"
            f"  spec: {spec.signature}\n"
            f"  not found in {spec.source_path}"
        )


def test_difficulty_bands_cover_the_range(specs):
    bands = {s.difficulty for s in specs}
    assert Difficulty.TRIVIAL in bands
    assert Difficulty.BASIC in bands
    assert Difficulty.INTERMEDIATE in bands
    assert Difficulty.FFI_FS in bands
    assert Difficulty.FFI_NET in bands


def test_ffi_tasks_declare_attrs_and_effects(specs):
    """FFI tasks require ring+trusted attrs and FFI/Unsafe effects."""
    ffi_tasks = [s for s in specs if s.difficulty in (Difficulty.FFI_FS, Difficulty.FFI_NET)]
    assert ffi_tasks, "expected at least one FFI task"
    for spec in ffi_tasks:
        assert "#[ring(outer)]" in spec.required_attrs
        assert "#[trusted]" in spec.required_attrs
        assert "FFI" in spec.required_effects
        assert "Unsafe" in spec.required_effects


def test_each_task_has_at_least_one_input(specs):
    for spec in specs:
        assert spec.inputs, f"{spec.id} has no inputs"


def test_filter_by_id(tasks_dir):
    filtered = load_tasks(tasks_dir, only=["task001_echo"])
    assert len(filtered) == 1
    assert filtered[0].id == "task001_echo"


def test_filter_unknown_id_raises(tasks_dir):
    with pytest.raises(ValueError, match="not found"):
        load_tasks(tasks_dir, only=["task999_nope"])


# The four @Secret-input tasks. Since 2026-11-10 every host refuses a tool entry whose result is
# declared above @Public (decision a of the 2026-11-10 audit, HB-02), so these teach an explicit,
# granted release: the entry takes a `Declassify` capability the host grants and returns @Public.
SECRET_RELEASE_TASKS = (
    "task101_secret_length",
    "task103_secret_mask",
    "task105_secret_xor_hex",
    "task121_secret_rot13",
)


def _result_labels(signature: str) -> list[str]:
    """The labels a `tool_main` signature declares on its RESULT (between `->` and the effect row
    or the end), e.g. ["Secret"] for `-> i64 @Secret ! { Alloc }`."""
    result = signature.split("->", 1)[1].split("!", 1)[0]
    return re.findall(r"@(\w+)", result)


def test_no_task_declares_a_result_above_public(specs):
    """No task may teach an entry that every host refuses. Anti-stub first: the detector must see
    a planted label on a result, and must not mistake an input's label for one."""
    assert _result_labels("pub fn tool_main(a: i64, b: i64) -> i64 @Secret ! { Alloc }") == ["Secret"]
    assert _result_labels("pub fn tool_main(a: i64 @Secret, b: i64 @Secret) -> i64 ! { Alloc }") == []
    for spec in specs:
        assert _result_labels(spec.signature) == [], f"{spec.id}: {spec.signature}"


def test_a_granted_capability_is_declared_in_source_not_hidden(specs):
    """The prompt tells an agent to declare a granted capability's type and take it as a
    parameter, never lists it among the grants the source must not mention (H3 review round 1):
    the four tasks' reference sources do both, and the required signature names the parameter."""
    from sigil_bench.generator import _build_user_message

    hidden = "## Host-supplied grants (informational — do NOT mention in source)"
    declared = "## Host-granted capabilities (declare each in source)"
    by_id = {spec.id: spec for spec in specs}
    for task_id in SECRET_RELEASE_TASKS:
        message = _build_user_message(by_id[task_id], [])
        assert hidden not in message, task_id
        assert declared in message, task_id
        assert "`Declassify`: declare `cap type Declassify {}`" in message, task_id
    # A task with I/O grants alone keeps the informational section and gains no capability one.
    io_only = next(spec for spec in specs if spec.required_grants.to_mcp().keys() == {"fs"})
    message = _build_user_message(io_only, [])
    assert hidden in message and declared not in message, io_only.id


def test_secret_tasks_release_through_a_granted_declassify(specs):
    by_id = {spec.id: spec for spec in specs}
    for task_id in SECRET_RELEASE_TASKS:
        spec = by_id[task_id]
        assert spec.required_grants.caps == ["Declassify"], task_id
        assert spec.required_grants.to_mcp() == {"caps": ["Declassify"]}, task_id
        assert "release: Declassify) -> i64 ! { Alloc }" in spec.signature, task_id
