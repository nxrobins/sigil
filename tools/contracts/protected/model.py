"""Audit the closed preparation, admission and release theorems at trust zero."""

import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "service"))
import audit  # noqa: E402

roots = audit.names(
    "Protected",
    "early window reference evaluated checked_cut check_iff layout "
    "agrees bounds guest advances no_restart admission protected_call routes admitted_guest "
    "release fail_closed before_effect single_attempt examples refusals "
    "both_restored retained_quarantine witness_loss fresh_receipt witness_advances",
)
source = b"\n".join(
    audit.c.read(HERE / f)
    for f in ("../Kernel.lean", "../guest/Guest.lean.in", "Admission.lean.in")
)
audit.check(source, roots)
print(len(roots), "protected roots", audit.c.sha(source))
