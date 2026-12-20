#!/usr/bin/env python3
"""Replay the two-section certificate at configurable rank."""
import argparse
from pathlib import Path
from runpy import run_path

SOURCE = Path(__file__).resolve().parents[2] / "burnside-6-4/verification/upper.py"


def engine(rank):
    namespace = run_path(str(SOURCE))["run"].__globals__
    namespace.update(D=rank, X=range(rank))
    return namespace


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rank", type=int, choices=range(2, 8))
    args = parser.parse_args()
    from type_ranks import replay
    replay(engine(args.rank))


if __name__ == "__main__":
    main()
