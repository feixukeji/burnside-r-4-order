#!/usr/bin/env python3
"""Run after lake build, with lake env python3 replay_modules.py.

Launch a separate leanchecker process for each proof module. Burnside.lean
only aggregates imports. A list of short module names selects a subset.
"""
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
available = sorted(p.stem for p in (root / "Burnside").glob("*.lean"))
names = sys.argv[1:] or available
for name in names:
    if name not in available:
        raise SystemExit(f"unknown module {name}")
    subprocess.run(["leanchecker", "-v", "Burnside." + name], cwd=root, check=True)
print(f"Successfully replayed {len(names)} modules.")

