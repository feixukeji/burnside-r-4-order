#!/usr/bin/env python3
"""Reconstruct lean input data using the paper's two ancillary programs.

The generators are outside the trusted proof. Run with --all to regenerate
the inputs and check all hashes, or with --compare to regenerate the inputs
and compare existing files directly. An existing file is never overwritten.
"""
from argparse import ArgumentParser
from bisect import bisect_right
from filecmp import cmp
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import runpy
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
DATA = ROOT / "Data"


def upper_input(src, dest):
    code = runpy.run_path(str(src / "upper.py"))
    low = code["Low"]()
    for weight in range(2, 7):
        low.extend(weight)
    old = bisect_right(low.w, 5)
    names = list("012345")
    for a, b in low.definition[6:]:
        names.append("s" + str(a) if a == b else names[a] + str(b))
    lines = [" ".join(names)]
    defined = set(low.definition[6:])
    for j in range(old):
        for i in range(j + 1):
            if low.w[j] + (1 if i == j else low.w[i]) > 6:
                continue
            tag = 0
            if (j, i) not in defined:
                tag = len(low.tail) + 1
                low.tail[j, i] = 1 << (tag - 1)
            lines.append(" ".join(map(str, [j, i, tag, *low.head.get((j, i), ())])))
    lines.append("samples")
    rows = code["Rows"](len(low.tail))

    def offer(v, label):
        before = len(rows.queue)
        rows.add(v)
        if len(rows.queue) != before:
            lines.append(" ".join(map(str, label)))

    for x in range(old):
        for b in range(x, old):
            if 1 + low.w[x] + low.w[b] > 6:
                break
            for a in range(b, old):
                if a > b and low.w[a] + low.w[b] + low.w[x] > 6:
                    break
                left, u = low.branch((), a, b, (x,))
                right, v = low.branch((a,), b, x, ())
                if left != right:
                    raise ValueError("overlap disagreement")
                offer(u ^ v, [0, a, b, x])

    def words(weight, start=0):
        if weight == 0:
            yield ()
            return
        for x in range(start, old):
            if low.w[x] > weight:
                break
            for t in words(weight - low.w[x], x + 1):
                yield (x,) + t

    for k in range(1, 7):
        for w in words(k):
            if len(rows.queue) == len(low.tail):
                break
            head, v = low.collect(w * 4)
            if head:
                raise ValueError("power disagreement")
            offer(v, [1, *w])
    # The certificate hashes cover the exact bytes, including the LF separators.
    (dest / "six.txt").write_bytes(("\n".join(lines) + "\n").encode("ascii"))


def lower_input(src, dest):
    core, marker, _ = (src / "lower.cpp").read_text(encoding="utf8").partition("int main()")
    if not marker:
        raise ValueError("expected the companion lower.cpp")
    source = dest / "export.cpp"
    source.write_bytes((core + (DATA / "export.cpp").read_text(encoding="utf8")).encode("utf8"))
    exe = dest / ("export.exe" if sys.platform == "win32" else "export")
    subprocess.run(["g++", "-O3", "-std=c++17", str(source), "-o", str(exe)], check=True)
    subprocess.run([str(exe)], cwd=dest, check=True)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true", help="also regenerate and compare existing inputs")
    parser.add_argument("--compare", action="store_true",
                        help="regenerate all inputs and compare existing files byte for byte instead of hashing")
    parser.add_argument("--source", type=Path, default=ROOT.parent / "verification",
                        help="directory containing upper.py and lower.cpp")
    args = parser.parse_args()
    expected = {}
    for line in (DATA / "SHA256SUMS").read_text(encoding="ascii").splitlines():
        checksum, path = line.split()
        expected[ROOT / path] = checksum
    missing = [p for p in expected if not p.exists()]
    with TemporaryDirectory(dir=ROOT) as tmp:
        dst = Path(tmp)
        if args.compare or args.all or ROOT / "Burnside" / "six.txt" in missing:
            upper_input(args.source, dst)
        if args.compare or args.all or any(p.parent == DATA for p in missing):
            lower_input(args.source, dst)
        if args.compare:
            for p in expected:
                proposed = dst / p.name
                if p.exists() and not cmp(p, proposed, shallow=False):
                    raise ValueError(f"generated data mismatch in {p.name}")
                if p.name == "actions.txt" and proposed.stat().st_size != 69552630:
                    raise ValueError("unexpected action table length")
            for p in expected:
                if not p.exists():
                    shutil.copyfile(dst / p.name, p)
                    print("generated", p.relative_to(ROOT), p.stat().st_size, "bytes")
                else:
                    print("matched", p.relative_to(ROOT))
            return
        for p, sha in expected.items():
            proposed = dst / p.name
            if proposed.exists() and digest(proposed) != sha:
                raise ValueError(f"generated data mismatch in {p.name}")
            if not p.exists():
                shutil.copyfile(proposed, p)
            if digest(p) != sha:
                raise ValueError(f"existing input mismatch in {p.name}")
            print("verified", p.relative_to(ROOT), sha)


if __name__ == "__main__":
    main()
