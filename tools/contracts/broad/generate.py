"""Resource-bounded internal renderer. No elaborator or file argument."""

import json
import resource
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import derive
from logic import c


def main():
    for k, limit in [
        (resource.RLIMIT_CPU, 20),
        (resource.RLIMIT_AS, 1536 * 1024 * 1024),
    ]:
        if k == resource.RLIMIT_AS and sys.platform == "darwin":
            continue
        soft, hard = resource.getrlimit(k)
        bound = min([limit] + [x for x in (soft, hard) if x != resource.RLIM_INFINITY])
        resource.setrlimit(k, (bound, bound))
    spec, hints, w, index, raw = json.loads(sys.stdin.buffer.read(8 * 1024 * 1024))
    script, stats = derive.script(spec, hints, w, index, bytes.fromhex(raw))
    sys.stdout.buffer.write(c.canonical([script.decode(), stats]))


if __name__ == "__main__":
    try:
        main()
    except c.Refused as e:
        sys.stdout.buffer.write(str(e).encode("ascii")[:128])
        sys.exit(2)
    except (
        ValueError,
        TypeError,
        IndexError,
        KeyError,
        AttributeError,
        RecursionError,
    ):
        sys.stdout.buffer.write(b"invalid contract, hint or operation")
        sys.exit(2)
