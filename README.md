# The orders of the free Burnside groups of exponent four

Xulei Sun, Ruiyang Hu and Siyan Li

**Theorem.** For each positive integer $r$, the free Burnside group $B(r,4)$ has order $2^{N_r}$, where

$$
N_r = \frac{(4+2\sqrt{2})^r-(4-2\sqrt{2})^r}{4\sqrt{2}}
      +(r-1)2^r+1-\binom r2-\binom r3-\binom r4.
$$

Theorem 2 gives the order of every lower central factor. The Lean 4 proofs cover both theorems in all ranks, and give the nilpotency class $3r-2$ for $r\ge 7$. In ranks 7, 8 and 9 the exponents $N_r$ are 123046, 837223 and 5709579, and the classes are 19, 22 and 25.

The [paper](main.pdf) describes the formal proof in Section 10. Section 9 gives a separate calculation in rank seven. The rank-six result used in both proofs is from [X. Sun and R. Hu, *The order of the six-generator free Burnside group of exponent four*](https://doi.org/10.5281/zenodo.25408570).

## Layout

| Path | Contents |
| --- | --- |
| [main.pdf](main.pdf), [main.tex](main.tex) | Paper and LaTeX source, with the bibliography included |
| `anc/code/`, `anc/data/`, `anc/runs/` | Numerical programs, inputs, tables and reference transcripts |
| [anc/lean/](anc/lean/README.md) | General Lean proofs, certificates, build and replay scripts |
| [anc/burnside-6-4/lean/](anc/burnside-6-4/lean/README.md) | Rank-six Lean sources, data generator and Lake manifest |
| [anc/burnside-6-4/verification/](anc/burnside-6-4/verification/README.md) | Rank-six numerical programs and reference outputs |
| `anc/reference/` | Lean build and replay records and axiom reports |

Run each set of commands from the repository root. To typeset the paper, run `pdflatex -halt-on-error main.tex` until the cross-references settle.

## Short numerical verification

Use Bash, Python 3.10 or later with NumPy and assertions enabled, `g++` with C++17, and `cmp`. Allow a few minutes on one core and 1 GiB of memory.

```sh
cd anc
PYTHON=python3 bash code/br4_exact/paper_replay.sh > runs/br4_paper/check.log
tail -1 runs/br4_paper/check.log
```

The last line should be `All replay checks passed.` This run checks the finite calculations, reads the two large rank-seven transcripts, recomputes the corrections in weights 8 and 13, and compares the resulting tables byte for byte. The original bounds 123047 and 123045 both become 123046. Appendix A gives the commands to regenerate the large transcripts. The upper and lower runs used about 22 and 32 GiB of memory, respectively. The lower run took about eight CPU hours.

## Build the formal proofs

Use Linux, elan with Lean 4.28.0, Bash, GNU Make, Python 3.10 or later and `g++` with C++17. A fresh mathlib installation needs Git and network access. Allow 16 GiB of RAM for a serial build and 15 GiB of free disk space in addition to the toolchain. The numerical replay is independent of this build.

```sh
cd anc/burnside-6-4/lean
python3 prepare.py --compare
lake exe cache get
cd ../..
bash lean/check.sh build
bash lean/check.sh audit
```

`prepare.py --compare` regenerates all four rank-six inputs. It compares the three supplied inputs byte for byte and creates `Data/actions.txt` (69,552,630 bytes). If the pinned mathlib cache is already available, omit `lake exe cache get` and set `BR4_PACKAGES` to the absolute path of its `.lake/packages` directory. The script uses only the external libraries there. It compiles both Burnside developments from their sources, with one process and one Lean thread by default.

The main theorems are `Br4.all_order`, `Br4.all_factors` and `Br4.all_nilpotency` in [AllSeeds.lean](anc/lean/AllSeeds.lean). [AllSeedsNumbers.lean](anc/lean/AllSeedsNumbers.lean) gives the three factor lists. The audit checks the statements against the quotient of the free group by all fourth powers. It checks the reported axiom lists against `propext`, `Classical.choice`, `Quot.sound`, `Lean.ofReduceBool` and `Lean.trustCompiler`. The last two reflect the use of compiled code to evaluate finite tests.

For a second check of the compiled modules, run:

```sh
bash anc/lean/check.sh replay
```

This uses `leanchecker` from the same toolchain. The [proof guide](anc/lean/README.md) describes the proof, the trust assumptions and the use of parallel jobs.

## License

The paper is licensed under [CC BY 4.0](LICENSE-paper.md). The code, Lean formalization, data and records are licensed under the [Apache License 2.0](LICENSE).
