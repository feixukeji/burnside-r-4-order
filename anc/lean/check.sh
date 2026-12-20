#!/usr/bin/env bash
# Compile the two developments from source, using only the external libraries
# from Lake's packages directory. Keep the two Audit modules separate.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
six=$(cd "$here/../burnside-6-4/lean" && pwd)
packages=${BR4_PACKAGES:-"$six/.lake/packages"}
if [[ ! -d "$packages/mathlib/.lake/build/lib/lean/Mathlib" ]]; then
    echo "Fetch the mathlib cache in anc/burnside-6-4/lean or set BR4_PACKAGES." >&2
    exit 1
fi
packages=$(cd "$packages" && pwd)
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-1}
jobs=${BR4_JOBS:-1}
[[ "$jobs" =~ ^[1-9][0-9]*$ ]] || { echo "BR4_JOBS must be positive." >&2; exit 1; }
cd "$six"
cmp lean-toolchain "$here/lean-toolchain"
lean --version
export LEAN_PATH="$six/.build"
for lib in "$packages"/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$lib"
done

build() {
    mkdir -p .build
    # Imports in these sources are single, unqualified import commands.
    # Only add edges for modules in the current package.
    awk '/^import [[:alnum:]_.]+$/ {
        src=FILENAME; sub(/[.]lean$/, "", src)
        dep=$2; gsub(/[.]/, "/", dep)
        if (dep !~ /^(Mathlib|Lean)\// && (dep !~ /^Burnside/ || rank6))
            print ".build/"src".olean: .build/"dep".olean"
    }' rank6="$1" "${@:2}" > .build/depends.mk
    make --no-print-directory -j"$jobs" -f "$here/Modules.mk" all
}

case ${1:-} in
    build)
        mkdir -p .build/Burnside
        build 1 *.lean Burnside/*.lean
        cd "$here"
        export LEAN_PATH="$here/.build:$LEAN_PATH"
        build 0 *.lean
        echo 'Both developments built.'
        ;;
    audit)
        cd "$here"
        export LEAN_PATH="$here/.build:$LEAN_PATH"
        bash statements.sh
        python3 - "$six/.build/axioms.txt" .build/axioms.txt <<'PY'
import re
import sys
from pathlib import Path

expected = {"propext", "Classical.choice", "Quot.sound", "Lean.ofReduceBool", "Lean.trustCompiler"}
def check(path, names):
    text = Path(path).read_text(encoding="utf-8")
    for name in names:
        rows = re.findall(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^]]*)\]", text)
        if not rows or any(set(map(str.strip, row.split(","))) != expected for row in rows):
            raise SystemExit(f"Missing or unexpected axiom list for {name}: {rows}")
        print(name, ":", " ".join(rows[0].split()))

check(sys.argv[1], ["Burnside.order_B64", "Burnside.Model.faithful_affine"])
check(sys.argv[2], ["Br4." + name for name in (
    "Face.all_seeds", "Polar.all_faces", "all_order", "all_factors", "all_nilpotency",
    "orders_789", "classes_789", "factors_7", "factors_8", "factors_9")])
PY
        echo 'Axiom lists checked.'
        ;;
    replay)
        python3 replay_modules.py
        cd "$here"
        export LEAN_PATH="$here/.build:$LEAN_PATH"
        printf '%s\n' *.lean | sed 's/\.lean$//' | xargs -n1 -P "$jobs" leanchecker -v
        echo 'All general-order modules replayed.'
        ;;
    *) echo "Usage: bash check.sh {build|audit|replay}" >&2; exit 2 ;;
esac
