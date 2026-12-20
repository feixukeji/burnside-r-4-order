# The general order and factor formulas in Lean

Start with [AllSeeds.lean](AllSeeds.lean). The group `Burnside.B r` is `PresentedGroup (Set.range (fun w : FreeGroup (Fin r) => w ^ 4))`. The rank-six package proves finiteness and nilpotence for every finite rank. Names in the general development have prefix `Br4`.

| Theorem | Conclusion |
| --- | --- |
| `all_order r` | `Nat.card (B r) = 2 ^ exponent r` and `(exponent r : ℝ) = closed r` |
| `all_factors r i` | `(L (B r) (i+1)).relIndex (L (B r) i) = 2 ^ predicted r (i+1)` |
| `all_nilpotency r hr` | `Group.nilpotencyClass (B r) = 3*r-2` for `hr : 7 ≤ r` |
| `orders_789`, `classes_789` | Orders and classes in ranks 7, 8 and 9 |
| [factors_7, factors_8, factors_9](AllSeedsNumbers.lean) | Lists of factor orders, beginning with the abelianization |

`L G i` denotes $\gamma_{i+1}(G)$. In [Formulas](Formulas.lean), `row s n` is the base-two logarithm of the full-support order at ordinary weight $n$. The binomial sum `predicted r n` includes every support of size $s$ in rank $r$. The sum over all weights gives `exponent r`. [Closed](Closed.lean) relates the integer formula to the expression with $\sqrt{2}$.

## Build and audit

Use the [commands at the repository root](../../README.md#build-the-formal-proofs). The two copies of `lean-toolchain` select Lean 4.28.0. The [Lake manifest](../burnside-6-4/lean/lake-manifest.json) pins mathlib and its dependencies. `BR4_PACKAGES` may point to a populated `.lake/packages` for this manifest. It should contain `mathlib/.lake/build/lib/lean/Mathlib` and the libraries built for its dependencies.

From `anc/`, after preparing the inputs and mathlib:

```sh
bash lean/check.sh build
bash lean/check.sh audit
bash lean/check.sh replay
```

* `build` runs GNU Make in each source directory. It derives dependencies from the imports, compiles the 65 modules under `Burnside/`, the aggregate import and the two rank-six diagnostics, and then the 540 general modules including [Audit](Audit.lean). A separate `.build/` in each directory holds the outputs and `axioms.txt`. A repeat build uses Make's timestamps. Use a fresh copy for a clean build or after changing the toolchain or library cache.
* `audit` uses [statements.sh](statements.sh) to type-check the order formula, the indexing of the factors and the class against the explicit presentation. It checks the two reports produced by `build`, including the lists for all ten final general and numerical results. A successful run ends with `Axiom lists checked.`
* `replay` starts a fresh `leanchecker` for each of the 65 rank-six proof modules and each of the 540 general modules. It repeats the reductions, and can take several hours. The aggregate import, rank-six audit and optional negative controls have no separate proof replay.

`BR4_JOBS` sets the number of parallel Make jobs and general replay processes. `LEAN_NUM_THREADS` sets the thread count per process. Both default to 1. Increase `BR4_JOBS` only if several simultaneous Lean processes fit in memory. The reference records are in [../reference/](../reference/). The scripts write new reports under `.build/` and leave the reference records alone.

## Reading the proof

The following modules give intermediate statements used to prove the three general theorems. Some state implications. Their hypotheses are discharged in [AllSeeds](AllSeeds.lean).

### Support and small ranks (Sections 2 and 8)

[Support](Support.lean) decomposes a factor by the commuting generator deletions. The corresponding splitting in [MonoSupport](MonoSupport.lean) is a bijection of sets at group level. [JointLayers](JointLayers.lean) gives the indices in the common kernel. [Small](Small.lean) and [Reduction](Reduction.lean) handle ranks through six, using the [rank-six proof](../burnside-6-4/lean/README.md). Equality with the total upper bound forces equality for each retained list contributing to it.

[Refutation](Refutation.lean) separates the full-support and ambient orders used in Section 9.3. In weight 13 the six five-letter supports account for 90 of the 694 dimensions, leaving 604. In weight 14 all 245 dimensions have full support.

### Multilinear commutators (Section 3)

[MarkRetention](MarkRetention.lean) passes to the quotient with elementary abelian normal closures of the generators while retaining the multilinear layer. [CubicPresentation](CubicPresentation.lean) and [CubicSpace](CubicSpace.lean) identify the full-support layer with a quotient of the space on permutations of the actors by contextual cubic sums. The converse uses affine permutations built from binary tests.

[ColorPairs](ColorPairs.lean) specifies the paired path tests. [PlaneTests](PlaneTests.lean) proves they descend to this quotient. [PairCount](PairCount.lean), [OddCorrection](OddCorrection.lean) and [PlanePell](PlanePell.lean) give the lower recurrence for the dimension of their image. [StablePaths](StablePaths.lean) and [ScalarSeparation](ScalarSeparation.lean) handle the split kernels and the two ordered comparisons. [ListDimension](ListDimension.lean), [CubicBridge](CubicBridge.lean) and [AllDiagonal](AllDiagonal.lean) give the exact dimensions in the group. These arguments prove the multilinear facts needed from Zhou and Gao.

### Engel commutators and repeated letters (Sections 4 and 5)

[EngelDerivative](EngelDerivative.lean) and [EngelTails](EngelTails.lean) control substitutions and the order of the tail letters. [Proposition12](Proposition12.lean) reduces the full-support ideal to at most $s-1$ pairs through a fixed vertex and $s$ choices of tripled letter. [ScalarFormula](ScalarFormula.lean) proves the parity formula for the functional. The affine witnesses of [WitnessBounds](WitnessBounds.lean) attain both bounds in [Theorem14](Theorem14.lean).

[PolarDescent](PolarDescent.lean) puts polarization on the quotient by the Engel ideal. Different profiles can intersect. [ProfileSum](ProfileSum.lean) takes a product of image orders and a **sum of subgroups** for the kernel. [VisibleRanks](VisibleRanks.lean) recovers the shorter path tests after identifying letters. [TripleChain](TripleChain.lean) lifts each triple using the six permutations of its three labels. [ExactProfiles](ExactProfiles.lean) gives the exact images and describes the possible one-dimensional kernel in each odd profile.

### Separating the remaining elements (Section 6)

[ExceptionReader](ExceptionReader.lean) treats the exceptional case of one double. For the other profiles [LocalResolutions](LocalResolutions.lean) resolves the double and triple positions, including the initial letter. [CircuitFormula](CircuitFormula.lean) and [CircuitDescent](CircuitDescent.lean) prove that one orientation contributes and that the test kills the Engel part. [TracePeel](TracePeel.lean) removes additional triples. [AllSignals](AllSignals.lean) applies the extra mark directly in each required weight. [AllLower](AllLower.lean) gives the lower bounds.

### Relations and the final count (Sections 7, 8 and 10)

[FaceReduction](FaceReduction.lean) reduces the relations to one equation for every odd $q\ge9$. [FaceSeven](FaceSeven.lean) treats seven letters. If $q\equiv3\pmod4$, [SeedThree](SeedThree.lean) proves the relation with no prescribed double by expanding deletion norms, computing end coefficients and accounting for the initial letter.

For $q\equiv1\pmod4$, Section 10.2 explains the alternative to the lift in Proposition 27. [SeedCyclicData](SeedCyclicData.lean) gives the six commutators and all 74 correction words. [SeedCyclicRun](SeedCyclicRun.lean) checks the identity in the faithful rank-six affine representation. [SeedCyclic](SeedCyclic.lean) transfers it to every exponent-four group. [SeedWall](SeedWall.lean) restricts the repeated letters in the corrections. [SeedTriangle](SeedTriangle.lean) and [SeedIntersect](SeedIntersect.lean) reduce the assertion to three calculations modulo these corrections.

[SeedInvisible](SeedInvisible.lean) uses the identity in the marked group. [SeedBalance](SeedBalance.lean) and [SeedOrdinary](SeedOrdinary.lean) control the leading terms and the end coefficients. [SeedCompare](SeedCompare.lean) leaves a single comparison. [SeedMachine](SeedMachine.lean) proves by kernel reduction that the six-step and two-step values agree for each state. [SeedScalar](SeedScalar.lean) uses period four and $q-3\equiv2\pmod4$ to finish. In [AllSeeds](AllSeeds.lean), `Face.all_seeds` and `Polar.all_faces` discharge the hypotheses of [OnlyFaces](OnlyFaces.lean).

### Weights seven and eight

[ListEliminate](ListEliminate.lean) bounds the multilinear dimension on seven letters by 85. [EightExact](EightExact.lean) gives dimension 204 on eight letters. On seven letters in weight eight, [StrongBound](StrongBound.lean) works successively modulo earlier repeated-letter images. [OddNorm](OddNorm.lean) and [OddProjection](OddProjection.lean) account for the effect of making the initial normal closure elementary abelian. At full support the correction either vanishes modulo $\gamma_9$ or belongs to the earlier image with the initial letter doubled. [FinalBound](FinalBound.lean) reduces the last count from 85 to 84. The seven counts sum to 600. [AllRanksEight](AllRanksEight.lean) combines the supports. The numerical transcripts of Section 9 do not enter the general proof.

## Inputs and trust

| File under `certificates/` | Reader |
| --- | --- |
| `T6.txt` | [ListsCalc](ListsCalc.lean) |
| `pair.txt` | [BlockData](BlockData.lean) |
| `probes7.txt` | [ProbeData](ProbeData.lean) |
| `mixed7.txt`, `fold8.txt` | [MoreProbes](MoreProbes.lean) |
| `cyclic.txt`, `modified.txt`, `separated.txt` | [PatchData](PatchData.lean) |
| `triple0.txt`, `triple1.txt` | [TriplesData](TriplesData.lean) |

[OddData](OddData.lean) also reads the [290 rows](../data/br4_exact/odd6.txt) used in the short numerical replay. The Python scripts in `certificates/` generate or compare proposals. Run generators in a separate copy as `generate.py` rewrites `T6.txt`. The cyclic identity of Section 10.2 is encoded directly in `SeedCyclicData.lean`.

For the final results Lean reports `propext`, `Classical.choice`, `Quot.sound`, `Lean.ofReduceBool` and `Lean.trustCompiler`. The last two arise from compiler evaluation of closed Boolean tests. The proof relies on Lean's kernel, the compiler and the execution of the compiled computations. The soundness of the tests is proved in Lean. Candidate searches, numerical transcripts and generator programs supply no axioms. `leanchecker` uses the same Lean implementation and retains the compiler assumptions.
