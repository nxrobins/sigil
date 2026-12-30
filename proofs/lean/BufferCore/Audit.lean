import Lean
import BufferCore.Controls

open Lean

-- Independent experiment. Never insert these results into a signed record.
run_cmd do
  let expected := #[`BufferCore.checked, `BufferCore.step_agrees, `BufferCore.meter_agrees,
    `BufferCore.compose, `BufferCore.stable, `BufferCore.reserve_exact,
    `BufferCore.reserve_failure, `BufferCore.disjoint, `BufferCore.write_frame,
    `BufferCore.exec_legal, `BufferCore.finish_legal, `BufferCore.ops_legal,
    `BufferCore.step_legal, `BufferCore.prefixes, `BufferCore.protected_world,
    `BufferCore.read_exact, `BufferCore.store_refused, `BufferCore.strip_exec,
    `BufferCore.strip_finish, `BufferCore.exec_coupled, `BufferCore.finish_coupled,
    `BufferCore.ops_coupled, `BufferCore.block_coupled, `BufferCore.block_stopped,
    `BufferCore.step_coupled, `BufferCore.run_coupled, `BufferCore.refusal,
    `BufferCore.reverse_wf, `BufferCore.upper_wf, `BufferCore.sort_wf,
    `BufferCore.Reaches.chain, `BufferCore.Reaches.weaken, `BufferCore.Reaches.done,
    `BufferCore.one, `BufferCore.word_exact, `BufferCore.add_word,
    `BufferCore.sub_word, `BufferCore.signed, `BufferCore.cmp,
    `BufferCore.byte, `BufferCore.packed_exact, `BufferCore.reject_negative,
    `BufferCore.returned, `BufferCore.correct, `BufferCore.Transform.length,
    `BufferCore.Transform.Ready.read, `BufferCore.Transform.Ready.write, `BufferCore.Transform.Ready.store,
    `BufferCore.Transform.put_get, `BufferCore.Transform.beginAt, `BufferCore.Transform.header,
    `BufferCore.Transform.nextWord, `BufferCore.Transform.toPtr, `BufferCore.Transform.rev_body,
    `BufferCore.Transform.upper_body, `BufferCore.Transform.body, `BufferCore.Transform.loop,
    `BufferCore.Transform.arrive, `BufferCore.Transform.funded, `BufferCore.Transform.verified,
    `BufferCore.Counting.bounded, `BufferCore.Counting.full, `BufferCore.Counting.small,
    `BufferCore.Counting.next, `BufferCore.Counting.multiplicity, `BufferCore.Counting.perm,
    `BufferCore.Counting.ordered, `BufferCore.Counting.size, `BufferCore.Counting.shorter,
    `BufferCore.Counting.room, `BufferCore.Counting.specification, `BufferCore.Counting.Space.read,
    `BufferCore.Counting.Space.write, `BufferCore.Counting.Space.keep, `BufferCore.Counting.cell,
    `BufferCore.Counting.store_bin, `BufferCore.Counting.first, `BufferCore.Counting.second,
    `BufferCore.Counting.third, `BufferCore.Counting.fourth, `BufferCore.Counting.change_hit,
    `BufferCore.Counting.change_bins, `BufferCore.Counting.allocate, `BufferCore.Counting.zero_step,
    `BufferCore.Counting.zero_loop, `BufferCore.Counting.initialized, `BufferCore.Counting.slot_addr,
    `BufferCore.Counting.slot_next, `BufferCore.Counting.increment, `BufferCore.Counting.count_loop,
    `BufferCore.Counting.counted, `BufferCore.Counting.assemble, `BufferCore.Counting.address,
    `BufferCore.Counting.enter_bucket, `BufferCore.Counting.emit, `BufferCore.Counting.leave_bucket,
    `BufferCore.Counting.append, `BufferCore.Counting.keep_bins, `BufferCore.Counting.copies,
    `BufferCore.Counting.outer, `BufferCore.Counting.funded, `BufferCore.Counting.verified,
    `BufferCore.after_failure, `BufferCore.no_recovery, `BufferCore.instruction_prefix,
    `BufferCore.recover, `BufferCore.refused_world,
    `BufferCore.Allocation.accounted, `BufferCore.Allocation.strip_bound, `BufferCore.Allocation.exec_mono,
    `BufferCore.Allocation.ops_mono, `BufferCore.Allocation.finish_mono, `BufferCore.Allocation.partial_le_step,
    `BufferCore.Allocation.run_mono, `BufferCore.Allocation.terminal_bound, `BufferCore.Allocation.peak,
    `BufferCore.unique,
    `BufferCore.all_tools, `BufferCore.bounds, `BufferCore.sound,
    `BufferCore.refresh_eq, `BufferCore.quick_eq]
  let env ← getEnv
  let mut actual := #[]
  for (name, info) in env.constants.toList do
    if (`BufferCore).isPrefixOf name && !name.isInternal then
      match info with
      | .axiomInfo _ => throwError "Unexpected buffer axiom {name}"
      | .thmInfo _ =>
        if (← findDeclarationRanges? name).isSome && !(← isProjectionFn name) then
          actual := actual.push name
      | _ => pure ()
  unless actual.size == expected.size && expected.all actual.contains do
    throwError "Unexpected buffer theorem inventory {actual}"
  for name in expected do
    let some info := env.find? name | throwError "Missing theorem {name}"
    logInfo m!"Statement {name} : {info.type}"
    let axioms ← collectAxioms name
    for dep in axioms do
      unless #[`propext, `Quot.sound, `Classical.choice].contains dep do
        throwError "Unexpected assumption {dep} in {name}"
    IO.println s!"Audited {name} {axioms}"
