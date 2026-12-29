import Lean
import ExpressionInterpreter.Controls

open Lean

-- Independent AIR refinement. Never insert these results into a signed record.
run_cmd do
  let expected := #[
    `ExpressionInterpreter.Args.at26,
    `ExpressionInterpreter.Args.at28,
    `ExpressionInterpreter.Args.at30,
    `ExpressionInterpreter.Args.at32,
    `ExpressionInterpreter.Args.at34,
    `ExpressionInterpreter.Args.at36,
    `ExpressionInterpreter.Keep.trans,
    `ExpressionInterpreter.Keys.loop,
    `ExpressionInterpreter.Keys.tag,
    `ExpressionInterpreter.Line.prepend,
    `ExpressionInterpreter.Line.write,
    `ExpressionInterpreter.Next.paid,
    `ExpressionInterpreter.Path.refl,
    `ExpressionInterpreter.Path.single,
    `ExpressionInterpreter.Path.trans,
    `ExpressionInterpreter.Returns.before,
    `ExpressionInterpreter.Stack.address,
    `ExpressionInterpreter.Stack.page,
    `ExpressionInterpreter.Stack.pop,
    `ExpressionInterpreter.Stack.push,
    `ExpressionInterpreter.action,
    `ExpressionInterpreter.all_inputs,
    `ExpressionInterpreter.arity,
    `ExpressionInterpreter.arm,
    `ExpressionInterpreter.backward,
    `ExpressionInterpreter.bad_head,
    `ExpressionInterpreter.begin_run,
    `ExpressionInterpreter.blank,
    `ExpressionInterpreter.bounded_fee,
    `ExpressionInterpreter.branch,
    `ExpressionInterpreter.chain_cost,
    `ExpressionInterpreter.chain_length,
    `ExpressionInterpreter.checked,
    `ExpressionInterpreter.consume,
    `ExpressionInterpreter.copy_all,
    `ExpressionInterpreter.copy_byte,
    `ExpressionInterpreter.copy_setup,
    `ExpressionInterpreter.copy_test,
    `ExpressionInterpreter.decimal,
    `ExpressionInterpreter.depth,
    `ExpressionInterpreter.digit,
    `ExpressionInterpreter.digit_test,
    `ExpressionInterpreter.div10,
    `ExpressionInterpreter.error,
    `ExpressionInterpreter.exact_run,
    `ExpressionInterpreter.fetch,
    `ExpressionInterpreter.finish_empty,
    `ExpressionInterpreter.first_digit,
    `ExpressionInterpreter.footprint,
    `ExpressionInterpreter.height_test,
    `ExpressionInterpreter.init_pop,
    `ExpressionInterpreter.insufficient,
    `ExpressionInterpreter.joint,
    `ExpressionInterpreter.last,
    `ExpressionInterpreter.left_test,
    `ExpressionInterpreter.literal,
    `ExpressionInterpreter.loop,
    `ExpressionInterpreter.magnitude,
    `ExpressionInterpreter.mask_byte,
    `ExpressionInterpreter.missing,
    `ExpressionInterpreter.more,
    `ExpressionInterpreter.negate,
    `ExpressionInterpreter.next_digit,
    `ExpressionInterpreter.octet_store,
    `ExpressionInterpreter.original,
    `ExpressionInterpreter.pack,
    `ExpressionInterpreter.pop_byte,
    `ExpressionInterpreter.pop_test,
    `ExpressionInterpreter.pop_word,
    `ExpressionInterpreter.price_tree,
    `ExpressionInterpreter.print_word,
    `ExpressionInterpreter.push_word,
    `ExpressionInterpreter.range,
    `ExpressionInterpreter.refusal,
    `ExpressionInterpreter.reject_arity,
    `ExpressionInterpreter.rem10,
    `ExpressionInterpreter.resume_more,
    `ExpressionInterpreter.right_test,
    `ExpressionInterpreter.set_sign,
    `ExpressionInterpreter.setup,
    `ExpressionInterpreter.sharp,
    `ExpressionInterpreter.sign,
    `ExpressionInterpreter.sign_bit,
    `ExpressionInterpreter.signed_line,
    `ExpressionInterpreter.signed_ops,
    `ExpressionInterpreter.size_test,
    `ExpressionInterpreter.start_left,
    `ExpressionInterpreter.start_right,
    `ExpressionInterpreter.store_all,
    `ExpressionInterpreter.store_byte,
    `ExpressionInterpreter.store_digit,
    `ExpressionInterpreter.store_test,
    `ExpressionInterpreter.tail_bound,
    `ExpressionInterpreter.take_one,
    `ExpressionInterpreter.take_two,
    `ExpressionInterpreter.truncated,
    `ExpressionInterpreter.underflow,
    `ExpressionInterpreter.unique_fee,
    `ExpressionInterpreter.unknown,
    `ExpressionInterpreter.valid_bill,
    `ExpressionInterpreter.valid_fee,
    `ExpressionInterpreter.witness_cost,
    `ExpressionInterpreter.write_high]
  let env ← getEnv
  let mut actual := #[]
  for (name, info) in env.constants.toList do
    if (`ExpressionInterpreter).isPrefixOf name && !name.isInternal then
      match info with
      | .axiomInfo _ => throwError "Unexpected interpreter refinement axiom {name}"
      | .thmInfo _ =>
        if (← findDeclarationRanges? name).isSome && !(← isProjectionFn name) then
          actual := actual.push name
      | _ => pure ()
  unless actual.size == expected.size && expected.all actual.contains && actual.all expected.contains do
    throwError "Unexpected interpreter refinement theorem inventory {actual}"
  for name in expected do
    let some info := env.find? name | throwError "Missing theorem {name}"
    logInfo m!"Statement {name} : {info.type}"
    let axioms ← collectAxioms name
    for dep in axioms do
      unless #[`propext, `Quot.sound, `Classical.choice].contains dep do
        throwError "Unexpected assumption {dep} in {name}"
    IO.println s!"Audited {name} {axioms}"
