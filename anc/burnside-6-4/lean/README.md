# The order of B(6,4) in Lean

The entry point is [Burnside/OrderTheorem.lean](Burnside/OrderTheorem.lean). The statement has no certificate or numerical hypotheses.

```lean
theorem order_B64 : Nat.card (B 6) = 2^18191 := le_antisymm upper lower
```

[Free.lean](Burnside/Free.lean) presents the group by the fourth powers of **every** element of the free group on `Fin 6`. [Audit.lean](Audit.lean) checks the order again with this definition written out. The separate theorem `Burnside.finiteB` rules out any ambiguity about `Nat.card` for infinite types.

## Reproduce the proof

For the combined build, follow the [general proof guide](../../lean/README.md).
Its `python3 prepare.py --compare` regenerates every input, compares all
existing files byte for byte and writes the missing 69,552,630-byte action
table. On a fresh copy there is no archived action table to compare. Lean
checks the decoded table in either build. The following standalone commands
use the original digest checks and Lake's own build directory.

The toolchain is Lean 4.28.0 with mathlib at commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. The Lake manifest pins the dependencies. From a fresh extraction, enter this directory. Use a Lean installation with Lake and the pinned toolchain, Git and Python 3. The compact preprint distribution also needs a C++17 compiler called `g++` to reconstruct the large action table.

```sh
python3 prepare.py
lake exe cache get
lake build
lake env lean Audit.lean
```

On Windows use `py -3 prepare.py` or `python prepare.py` if the interpreter has no `python3` command. The generator writes LF separators directly for `six.txt`, `parents.txt` and `children.txt`. SHA-256 verification uses the exact bytes of all four files. Avoid automatic line-ending conversion in these inputs.

The archive with all four data files can run the Lean build without Python or C++. Fetching library dependencies and their cache requires network access on a fresh machine. The cache command is optional if building mathlib locally. The two large lower-bound modules and the class-six and propagation modules can take several minutes each. Leave room for several gigabytes per simultaneous job. Starting with `export LEAN_NUM_THREADS=8` is reasonable on a workstation. The development run used 64-bit Linux.

For a second replay from the imported environments, run the following after the build.

```sh
lake env python3 replay_modules.py
```

This runs the Lean distribution's `leanchecker` once for each of the 65 proof modules under `Burnside/`. At the project root, `Burnside.lean` only imports modules. `Audit.lean` and `Negative.lean` are separate diagnostics. Running one process per module avoids a crash observed when replaying multiple large compiled computations in one process. A list of module names restricts the replay, for example `lake env python3 replay_modules.py Upper Lower OrderTheorem`. A restricted run reuses the imported declarations. The full run repeats the large computations. This tool uses the same Lean implementation.

## What is trusted

The project contains no local axioms, admitted proofs, foreign functions or custom code replacing proof definitions. The finite calculations are Boolean functions in Lean, with soundness proofs about the decoded data. Large calls use the standard compiler-backed reduction primitive `Lean.ofReduceBool` on named closed computations in imported modules. Naming the inputs makes them available to the replay interpreter. This adds trust in the compiler and execution environment. The axiom output for `Burnside.order_B64` is

```text
[propext, Classical.choice, Lean.ofReduceBool, Lean.trustCompiler, Quot.sound]
```

The audit also walks the declarations reachable from each theorem in the checked environment. It checks that the upper proof reaches its four finite tests and has no dependency on the affine data or the lower theorem. It checks that the lower proof reaches its five tests and has no dependency on the class-six data or the upper theorem. The order theorem reaches all nine checks. The faithfulness proof additionally reaches the separate check on the first three weights.

A kernel-only reduction of the large Boolean computations is outside this verification. The generator, transcripts, proposed ranks, and hashes are not proof rules. The names and sizes used as targets have to pass their respective checks.

## Reading the development

All declarations below are in the namespace `Burnside`. The notation `L G i` means the paper's lower central subgroup of weight `i + 1`. The map `q i` is the quotient by `L G i`.

| Result | Where to read |
| --- | --- |
| Finiteness, the 2-group argument and termination of a stabilized series | [Sanov](Burnside/Sanov.lean), [Series](Burnside/Series.lean) |
| Abelianization and the exact order through weight three | [Abelian](Burnside/Abelian.lean), [Tests](Burnside/Tests.lean), [Third](Burnside/Third.lean) |
| Squares, differences and propagation | [Squares](Burnside/Squares.lean), [Difference](Burnside/Difference.lean), [Variation](Burnside/Variation.lean), [High](Burnside/High.lean), [Rows](Burnside/Rows.lean), [Transport](Burnside/Transport.lean) |
| Power and commutator collection, residual equations and initialization | [Collect](Burnside/Collect.lean), [Names](Burnside/Names.lean), [Lift](Burnside/Lift.lean), [Projection](Burnside/Projection.lean), [WordOps](Burnside/WordOps.lean), [Bridge](Burnside/Bridge.lean) |
| `upper`, `terminates` | [Upper](Burnside/Upper.lean) |
| Odd words, ninth term, all-word cubic criterion | [Reach](Burnside/Reach.lean), [Orbit](Burnside/Orbit.lean), [Nielsen](Burnside/Nielsen.lean), [Parity](Burnside/Parity.lean), [Cubic](Burnside/Cubic.lean), [Checks](Burnside/Checks.lean) |
| Ring, filtration and substitutions | [Actions](Burnside/Actions.lean), [Algebra](Burnside/Algebra.lean), [Degree](Burnside/Degree.lean), [Morphisms](Burnside/Morphisms.lean), [Automorphisms](Burnside/Automorphisms.lean), [AllUnits](Burnside/AllUnits.lean) |
| Affine law, error bounds, actual commutator words | [Affine](Burnside/Affine.lean), [Precision](Burnside/Precision.lean), [TripleAction](Burnside/TripleAction.lean), [Children](Burnside/Children.lean) |
| Binary rank and its implication for group indices | [Rank](Burnside/Rank.lean), [Count](Burnside/Count.lean), [Lower](Burnside/Lower.lean) |
| `order_B64`, `class_B64`, `factors_B64`, `second_factor`, `higher_factors` | [OrderTheorem](Burnside/OrderTheorem.lean), [Factors](Burnside/Factors.lean) |
| Injective affine realization | [Detected](Burnside/Detected.lean), [FirstHit](Burnside/FirstHit.lean), [Faithful](Burnside/Faithful.lean) |

The records in [Order](Burnside/Order.lean) and [Witness](Burnside/Witness.lean) give sufficient abstract criteria. The final proof uses direct spanning and rank estimates. In particular it requires no inhabitant of `ColumnCertificate`, `BlockCertificate`, or `AffineCertificate` as an assumption.

## Numerical inputs and checks

* `Burnside/six.txt` lists the names, proposed relations and selected overlaps or fourth powers. Every nondefining equation has an error coordinate. [LowRun](Burnside/LowRun.lean) verifies full rank on these coordinates and [HighRun](Burnside/HighRun.lean) verifies the transition checks up to weight seventeen. The class-six residual proof works successively in the genuine quotients. Either a failed collection or an unmatched overlap contributes the zero row.
* `Data/parents.txt` gives a degree, parent and last letter per basis vector, with high degrees first. `Data/actions.txt` encodes six right maps followed by six left maps. Each basis image ends with a space. Starting at position −1, a code point above 32 advances by its value minus 32 and toggles that bit. [TableRun](Burnside/TableRun.lean) checks the filtration, basis actions, commutation, generator cubes, sandwich identity, four substitutions and the reversing map with its trace identity.
* `Data/children.txt` gives the weight, parent and final letter of each selected commutator. At weight three the parent is the first two digits in base six. [RankRun](Burnside/RankRun.lean) verifies all ten blocks above weight three. [FirstRun](Burnside/FirstRun.lean) supplies the additional check inside the affine image. Its first three ranks are 6, 21 and 70. The second of these counts squares and pair commutators together. This count is used only for faithfulness.

To regenerate every input and compare hashes, run `python3 prepare.py --all`. It uses `upper.py` and `lower.cpp` from the sibling `verification/` directory. An alternate path can be specified with `--source`. It does not overwrite existing data. `Data/SHA256SUMS` lists the expected files. The Lean files read the data with `include_str`. When experimenting with modified inputs, use a fresh build directory to avoid stale compiled constants.

Optional negative tests run with `lake env lean --run Negative.lean`. They reject a missing slot table, a deleted equation, an undersized weight-seven bound, a false generator cube and a missing set of commutator proposals. They do not enter the proof.

