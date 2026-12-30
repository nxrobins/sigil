"""Exercise missing, changed and re-pinned evidence against an M6 replay."""

import argparse
import json
import subprocess
import sys
import tempfile
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import host_replay as replay
from host_replay import approval, bounded, sha, supervise


def reject(fn, *args):
    try:
        fn(*args)
    except (ValueError, OSError):
        return 1
    raise AssertionError(f"{fn.__name__} accepted changed evidence")


def publication():
    # Exercise the real temporary-file and atomic link sequence with a
    # minimal packet. Neither stray files nor a second commit are allowed.
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        meta = {"order": []}
        raw = b"{}\n"
        path = root / "manifest.json"
        extra = root / "extra"
        replay.write(root, {"supplement.log": replay.SUPPLEMENT, "extra": b""})
        replay.require(
            reject(replay.publish, root, meta, raw, lambda: None) and not path.exists(),
            "stray evidence",
        )
        extra.unlink()

        def cancelled():
            raise ValueError("cancelled before publication")

        reject(replay.publish, root, meta, raw, cancelled)
        replay.check_files(root, meta, False)
        replay.publish(root, meta, raw, lambda: None)
        replay.check_files(root, meta, True)
        reject(replay.publish, root, meta, b"replacement", lambda: None)
        replay.require(bounded(path) == raw, "replaced manifest")


def scheduling(order):
    # Exercise the real pool without timing assertions or expensive Lean runs.
    seen = []
    with patch.object(
        replay, "ThreadPoolExecutor", wraps=replay.ThreadPoolExecutor
    ) as pool:
        replay.run_families(order, seen.append)
    pool.assert_called_once_with(max_workers=2)
    replay.require(sorted(seen) == sorted(order), "missing or repeated host family")

    timeout = subprocess.TimeoutExpired(["lean", "Run.lean"], 300)

    def expire(key):
        if key == order[-1]:
            raise timeout

    try:
        replay.run_families(order, expire)
    except TimeoutError as exc:
        replay.require(
            exc.__cause__ is timeout and order[-1] in str(exc), "lost family timeout"
        )
    else:
        raise AssertionError("accepted incomplete host replay")


def main(folder, pin):
    publication()
    meta, sources = replay.reviewed()
    scheduling(meta["order"])
    raw = replay.certificate(meta, replay.binding())
    replay.check_manifest(raw, bounded(folder / "manifest.json"), pin)
    replay.check_files(folder, meta, True)
    count = reject(replay.check_manifest, raw, raw, bytes(32))

    def changed(value):
        edit = supervise.certificate(value)
        return reject(replay.check_manifest, raw, edit, bytes.fromhex(sha(edit)))

    for field in json.loads(raw):
        value = json.loads(raw)
        value.pop(field)
        count += changed(value)
    for field, bad in [
        ("status", "approved"),
        ("policy_review", "complete"),
        ("authorizes_execution", True),
        ("authorizes_execution", 0),
    ]:
        count += changed(json.loads(raw) | {field: bad})
    for field in json.loads(raw)["binding"]:
        value = json.loads(raw)
        value["binding"].pop(field)
        count += changed(value)

    outputs = {}
    for key in meta["order"]:
        suite = meta["families"][key]
        inputs = replay.assemble(key, suite, sources, outputs)
        files = replay.read(folder, key)
        validate = replay.adapter(key).validate
        validate(inputs, files)
        for name, data in files.items():
            count += reject(
                validate, inputs, {k: v for k, v in files.items() if k != name}
            )
            count += reject(validate, inputs, files | {name: data + b"!"})
        count += reject(validate, inputs, files | {"extra": b""})
        count += reject(
            replay.assemble, key, suite | {"inputs_sha256": "0" * 64}, sources, outputs
        )
        for field in json.loads(raw)["families"][key]:
            value = json.loads(raw)
            value["families"][key].pop(field)
            count += changed(value)
        outputs[key] = files

    # A symlink must fail even if its target is the authentic output.
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        key = meta["order"][0]
        (root / key).symlink_to((folder / key).resolve())
        count += reject(replay.read, root, key)
        (root / key).unlink()
        replay.write(root / key, outputs[key])
        replay.read(root, key)
        item = root / key / "audit.log"
        item.unlink()
        item.symlink_to((folder / key / item.name).resolve())
        count += reject(replay.read, root, key)
    print(
        f"Refused {count} altered inputs, outputs and records across {len(outputs)} families."
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("pin", type=approval.field)
    args = parser.parse_args()
    main(args.directory, args.pin)
