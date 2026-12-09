# Linear bounds for equitable and strongly equitable DP-coloring

Qian Peng (corresponding author) and Peiwei Wu · 9 December 2026 · Version 2.0.0  
Correspondence may be addressed to qianpeng@student.unimelb.edu.au.

[Manuscript (PDF)](linear_equitable_dp_coloring.pdf) · [LaTeX source](linear_equitable_dp_coloring.tex) · [Lean 4 formalization](lean/) · [Citation](CITATION.cff)

For graphs of maximum degree at most Δ, let **g(Δ)** and **gₛₑ(Δ)** denote the thresholds for equitable and strongly equitable DP-colorability. They quantify over every list size at least the threshold and every cover, including partial edge matchings. For positive Δ, both thresholds have linear order. This answers Remark 2 of Kierstead, Kostochka and Xiang. [Original question, Section 6](https://arxiv.org/pdf/2605.17783v1)

| Setting | Sufficient list size |
| --- | --- |
| Equitable, arbitrary covers | k ≥ 100Δ |
| Strongly equitable, arbitrary covers | k ≥ 332Δ |
| Strongly equitable when 3n ≥ 2mk, with m = ⌈n/k⌉ | k ≥ 200Δ, including every m ≥ 3 |
| Injective, arbitrary covers on n ≤ k vertices | k ≥ 100Δ |
| Strongly equitable, common palette | k ≥ ⌈1 + 256Δ/27⌉. For Δ ≥ 2, 10Δ suffices. For Δ = 1, all k ≥ 3 suffice. |

The lower bound is 2Δ + 1 already for ordinary equity. In the proof, a matroid limits the number of full classes. Fixing slots of small support leaves a board on which reversible exchanges bound each conflict probability under conditioning. Keeping the support in this bound gives distinct estimates for the row and slot cliques.

Theorem 3 gives a limitation on extending an arbitrary exterior coloring. For every Δ ≥ 2, one finite Δ-regular graph has an obstructing plain cover and balanced exterior assignment for every chosen k-set through k = Δ(Δ−1)/2 + 1. The cover may depend on the set. A separate construction uses incidence between points and nonvertical lines over a prime field. At the dense endpoint 2Δ < n, the paper proves injectivity for plain n-covers whose edge matchings lie in a common involution. The arbitrary-cover dense endpoint and the plain-witness question for all k remain open.

## Lean 4 formalization and double-kernel verification

The `lean/` directory contains a complete, end-to-end Lean 4 formalization (`leanprover/lean4:v4.35.0` over Mathlib; 22 source files, 9,665 lines) covering every clause of Theorems 1, 2, and 3:

- `lean/LinearDP/SpecGate.lean`: Pure Mathlib `SimpleGraph` statements of Theorems 1, 2, and 3 (`Theorem1Stmt`, `Theorem2Stmt`, `Theorem3Stmt`), with zero internal proof dependencies.
- `lean/LinearDP/Contracts.lean`: Shared slot, quota-matroid, and independence-polynomial definitions and inter-module interfaces.
- `lean/LinearDP/Foundations.lean` (`QuotaRado`, `ClusterExpansion`, `AuxReductions`): Lemma 1 (quota matroid), Rado's transversal criterion, Lemma 2 (conditional cluster expansion over `ℚ`) and the four-clique bound, edgeless-graph coloring, padding reductions, and the `K_{Δ,Δ}` lower bound.
- `lean/LinearDP/GeneralDP.lean` (`Params`, `BoardPrep`, `Switches`, `CliqueSums`): Board preparation, reversible switches, conditional avoidance, and rational clique-sum bounds for Theorem 1 (`100Δ`, `200Δ`, `332Δ`).
- `lean/LinearDP/PlainAndDegOne.lean` (`PlainCover`, `DegOne`): Block-permutation cluster expansion for plain covers (`⌈1 + 256Δ/27⌉`, `10Δ` for `Δ ≥ 2`) and the direct induction for `Δ = 1, k ≥ 3` (Theorem 2).
- `lean/LinearDP/BarriersAndInvolution.lean` (`ExteriorObstruction`, `C4FreeBarrier`, `AffinePlane`, `HighGirthBarrier`, `ConstInvolution`): Exterior-degree obstructions, `C₄`-free and affine-plane constructions, high-girth Cayley graphs, and complement maximum-matching colorings for constant involutions (Theorem 3).
- `lean/LinearDP/MainTheorem.lean`: Final assembly proving `theorem_1`, `theorem_2`, `theorem_3`, and `all_main_theorems`, together with definitional `rfl` checks (`spec_gate_theorem1_rfl`, `spec_gate_theorem2_rfl`, `spec_gate_theorem3_rfl`) locking the proved terms directly to `SpecGate`.

The formalization contains zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide` or unsafe overrides; `#print axioms` reports strictly `[propext, Classical.choice, Quot.sound]`. From `lean/`, run the standalone audit script (requires Lean `v4.35.0` and built Mathlib dependencies via `lake exe cache get`):

```sh
cd lean
python3 check_lean.py --fresh
```

This checks source hygiene, runs a zero-warning `lake --wfail build LinearDP LinearDP.MainTheorem`, verifies `#print axioms`, exports the closed proof terms via `leanexport`, replays them through `leanchecker --from-export`, `leanchecker-paranoid --from-export`, and `leanchecker --fresh`, and independently type-checks all 14,056 exported declarations in the Rust kernel `nanoda_bin` with zero errors.

## Reproducing the Python calculations

From the repository root, run the standalone Python verifier with Python 3.8 or later. It uses the standard library, sets `OMP_NUM_THREADS=1`, runs the checks under `PYTHONHASHSEED=1` and `42`, and compares the serialized outputs before writing the summary.

```sh
python3 scripts/verify_linear_equitable_dp.py
shasum -a 256 -c SHA256SUMS.txt
```

The three degree bounds have rational certificates valid on entire half-lines. The finite checks include 100,128 slot-subset ranks, 53,152 contraction and closure comparisons, 101 prepared boards tested by integral flow, 8,592 decoded two-switch paths, and 147,905 labeled graph–involution pairs through six vertices. The manuscript proves the statements for general graphs. The summary records the exact scope and counts of the computations. [Verifier](scripts/verify_linear_equitable_dp.py) · [Verification summary](verification_summary.json)

The supplied PDF was built with Tectonic 0.17.0 using `SOURCE_DATE_EPOCH=1796774400 tectonic linear_equitable_dp_coloring.tex`. The manuscript, source, Lean 4 formalization, and verifiers are distributed under the [MIT license](LICENSE).
