#!/bin/bash
# From the project root. Long rank-seven computations have separate commands.
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
py=${PYTHON:-python3}
out=runs/br4_paper
mkdir -p "$out"
(cd code/br4 && "$py" -B -S -c 'import groups; groups.small_laws()')
for check in local boundary scalar_all star; do
    "$py" -B -S "code/br4_exact/$check.py"
done
"$py" -B -S code/br4_exact/boundary.py --six
"$py" -B -S code/br4_exact/final.py --offline
tmp=$(mktemp -d "$out/replay.XXXXXXXX")
trap 'rm -f "$tmp/polar" "$tmp"/*.log "$tmp"/*.tsv; rmdir "$tmp"' EXIT
g++ -std=c++17 -O3 code/b74/polar13.cpp -o "$tmp/polar"
"$tmp/polar" > "$tmp/polar13.log"
"$py" -B -S code/br4_final_audit/weight8.py > "$tmp/weight8.log"
"$py" -B code/b74/fold13.py > "$tmp/fold13.log"
"$py" -B -S code/b74/weight13.py > "$tmp/weight13.log"
for name in polar13 weight8 fold13 weight13; do
    cmp "$tmp/$name.log" "runs/b74/$name.log"
    cat "$tmp/$name.log"
done
"$py" -B -S code/b74/report.py --upper-r7 data/b74/upper-37729437.log \
   --lower-r7 data/b74/lower-overlap.log --out "$tmp" > "$tmp/report-r7.log"
cmp "$tmp/report-r7.log" runs/b74/report-r7.log
for name in layers support types exceptions; do
    cmp "$tmp/$name.tsv" "data/b74/$name.tsv"
done
grep 'matched computational bounds' "$tmp/report-r7.log"
echo 'All replay checks passed.'
