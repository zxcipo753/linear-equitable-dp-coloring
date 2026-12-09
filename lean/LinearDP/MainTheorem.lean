module

public import LinearDP.SpecGate
public import LinearDP.Contracts
public import LinearDP.Foundations
public import LinearDP.GeneralDP
public import LinearDP.PlainAndDegOne
public import LinearDP.BarriersAndInvolution

@[expose] public section

/-!
# Main Theorem Assembly

Wires together:
- `LinearDP.Foundations` (Quota matroid, Rado's criterion, conditional
  cluster expansion, 4-clique bound, edgeless SEDP, padding, KKX Example 5),
- `LinearDP.GeneralDP` (Sections 3–5 general linear DP-coloring engine),
- `LinearDP.PlainAndDegOne` (Section 6 plain covers and `Δ = 1, k ≥ 3`),
- `LinearDP.BarriersAndInvolution` (Section 7 quadratic exterior barriers
  and constant-involution dense endpoint),

to discharge the pure Mathlib `SimpleGraph` `rfl` Spec-Gates for Theorems 1, 2,
and 3 of *Linear bounds for equitable and strongly equitable DP-coloring*.
-/

namespace LinearDP

open LinearDP.SpecGate
open LinearDP.Contracts

universe u v

/-- **Theorem 1** (General linear bounds for EDP and SEDP coloring):
For every `Δ ≥ 1`:
- `2Δ + 1 ≤ g(Δ) ≤ 100Δ` and `g(Δ) ≤ g_se(Δ) ≤ 332Δ`,
- `100Δ` suffices for equity and `332Δ` for strong equity (arbitrary `V : Type u`, `C : Type v`),
- `200Δ` suffices for strong equity whenever `2 * k * ⌈n/k⌉ ≤ 3 * n` (in particular `⌈n/k⌉ ≥ 3`),
- `100Δ` suffices for an injective coloring whenever `1 ≤ n ≤ k`. -/
theorem theorem_1 : Theorem1Stmt.{u, v} :=
  theorem1_of_contracts.{u, v}
    LinearDP.Foundations.foundations_aux_reductions
    (LinearDP.GeneralDP.general_dp_theorem1
      LinearDP.Foundations.foundations_quota_rado
      LinearDP.Foundations.foundations_cluster_expansion
      LinearDP.Foundations.foundations_aux_reductions)

/-- **Theorem 2** (Plain covers and maximum degree one):
- Every plain `k`-cover of a graph with `maxDegree ≤ Δ` (`Δ ≥ 1`) admits a
  strongly equitable coloring when `k ≥ ⌈1 + 256Δ/27⌉` (in particular `10Δ` for `Δ ≥ 2`).
- For `Δ = 1`, every `k ≥ 3` suffices even for arbitrary covers. -/
theorem theorem_2 : Theorem2Stmt.{u, v} :=
  theorem2_of_contracts.{u, v}
    (LinearDP.PlainAndDegOne.plain_and_deg_one_theorem2
      LinearDP.Foundations.foundations_cluster_expansion
      LinearDP.Foundations.foundations_aux_reductions)

/-- **Theorem 3** (Quadratic exterior-extension barriers and constant-involution endpoint):
- (a) Every `C₄`-free `Δ`-regular graph with `|V| ≥ 2k` and `1 ≤ b ≤ k` satisfying
  `k < b(Δ - b + 1) - \binom{b}{2}` admits an exterior-extension obstruction on every `k`-set,
  realized in particular for prime `Δ ≥ 2` at `b = ⌊Δ/2⌋`, and for every `Δ ≥ 2` by a single
  finite `Δ`-regular graph of girth `> \binom{Δ}{2} + 1` for all `1 ≤ k ≤ \binom{Δ}{2} + 1`.
- (b) Every graph on `n ≥ 1` vertices with `2Δ(G) < n` admits an injective coloring for every
  plain `n`-cover whose matchings all lie in a single involution. -/
theorem theorem_3 : Theorem3Stmt.{u, v} :=
  theorem3_of_contracts.{u, v}
    LinearDP.BarriersAndInvolution.barriers_and_involution_theorem3

/-- Combined certification of all three main theorems (Theorems 1, 2, and 3). -/
theorem all_main_theorems :
    Theorem1Stmt.{u, v} ∧ Theorem2Stmt.{u, v} ∧ Theorem3Stmt.{u, v} :=
  ⟨theorem_1.{u, v}, theorem_2.{u, v}, theorem_3.{u, v}⟩

/-- Definitional `rfl` Spec-Gate check for Theorem 1 directly on Mathlib `SimpleGraph`. -/
theorem spec_gate_theorem1_rfl :
    Theorem1Stmt.{u, v} =
      ((∀ Δ : ℕ, 1 ≤ Δ →
          2 * Δ + 1 ≤ gThreshold Δ ∧
          gThreshold Δ ≤ 100 * Δ ∧
          HasEDPFrom Δ (gThreshold Δ) ∧
          gThreshold Δ ≤ gSeThreshold Δ ∧
          gSeThreshold Δ ≤ 332 * Δ ∧
          HasSEDPFrom Δ (gSeThreshold Δ)) ∧
        (∀ Δ k : ℕ, 1 ≤ Δ → 100 * Δ ≤ k →
          ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
            G.maxDegree ≤ Δ →
            ∀ {C : Type v} [DecidableEq C] (H : KCover G C k),
              ∃ f : V → C, H.IsEquitableColoring f) ∧
        (∀ Δ k : ℕ, 1 ≤ Δ → 332 * Δ ≤ k →
          ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
            G.maxDegree ≤ Δ →
            ∀ {C : Type v} [DecidableEq C] (H : KCover G C k),
              ∃ f : V → C, H.IsStronglyEquitableColoring f) ∧
        (∀ Δ k : ℕ, 1 ≤ Δ → 200 * Δ ≤ k →
          ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
            G.maxDegree ≤ Δ →
            2 * k * cap (Fintype.card V) k ≤ 3 * Fintype.card V →
            ∀ {C : Type v} [DecidableEq C] (H : KCover G C k),
              ∃ f : V → C, H.IsStronglyEquitableColoring f) ∧
        (∀ Δ k : ℕ, 1 ≤ Δ → 200 * Δ ≤ k →
          ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
            G.maxDegree ≤ Δ →
            3 ≤ cap (Fintype.card V) k →
            ∀ {C : Type v} [DecidableEq C] (H : KCover G C k),
              ∃ f : V → C, H.IsStronglyEquitableColoring f) ∧
        (∀ Δ k : ℕ, 1 ≤ Δ → 100 * Δ ≤ k →
          ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
            G.maxDegree ≤ Δ →
            1 ≤ Fintype.card V → Fintype.card V ≤ k →
            ∀ {C : Type v} [DecidableEq C] (H : KCover G C k),
              ∃ f : V → C, H.IsInjectiveColoring f)) :=
  rfl

/-- Definitional `rfl` Spec-Gate check for Theorem 2 directly on Mathlib `SimpleGraph`. -/
theorem spec_gate_theorem2_rfl :
    Theorem2Stmt.{u, v} =
      ((∀ Δ k : ℕ, 1 ≤ Δ → Nat.ceil ((1 : ℚ) + (256 : ℚ) * (Δ : ℚ) / 27) ≤ k →
          ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
            G.maxDegree ≤ Δ →
            ∀ {C : Type v} [DecidableEq C] (H : KCover G C k),
              H.IsPlain →
              ∃ f : V → C, H.IsStronglyEquitableColoring f) ∧
        (∀ Δ k : ℕ, 2 ≤ Δ → 10 * Δ ≤ k →
          ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
            G.maxDegree ≤ Δ →
            ∀ {C : Type v} [DecidableEq C] (H : KCover G C k),
              H.IsPlain →
              ∃ f : V → C, H.IsStronglyEquitableColoring f) ∧
        (∀ k : ℕ, 3 ≤ k →
          ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
            G.maxDegree ≤ 1 →
            ∀ {C : Type v} [DecidableEq C] (H : KCover G C k),
              ∃ f : V → C, H.IsStronglyEquitableColoring f)) :=
  rfl

/-- Definitional `rfl` Spec-Gate check for Theorem 3 directly on Mathlib `SimpleGraph`. -/
theorem spec_gate_theorem3_rfl :
    Theorem3Stmt.{u, v} =
      ((∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
            (Δ k b : ℕ),
          IsC4Free G →
          G.IsRegularOfDegree Δ →
          2 * k ≤ Fintype.card V →
          1 ≤ b → b ≤ k →
          (k : ℤ) < (b : ℤ) * ((Δ : ℤ) - (b : ℤ) + 1) - ((b.choose 2 : ℕ) : ℤ) →
          HasExteriorObstruction G k) ∧
        (∀ Δ : ℕ, Nat.Prime Δ → 2 ≤ Δ →
          ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
            IsC4Free G ∧
            G.IsRegularOfDegree Δ ∧
            ∀ k : ℕ, 1 ≤ k →
              (k : ℤ) < ((Δ / 2 : ℕ) : ℤ) * ((Δ : ℤ) - ((Δ / 2 : ℕ) : ℤ) + 1) -
                (((Δ / 2).choose 2 : ℕ) : ℤ) →
              2 * k ≤ n ∧ HasExteriorObstruction G k) ∧
        (∀ Δ : ℕ, 2 ≤ Δ →
          ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
            G.IsRegularOfDegree Δ ∧
            ((Δ.choose 2 + 2 : ℕ) : ℕ∞) ≤ G.egirth ∧
            2 * (Δ.choose 2 + 1) ≤ n ∧
            ∀ k : ℕ, 1 ≤ k → k ≤ Δ.choose 2 + 1 →
              HasExteriorObstruction G k) ∧
        (∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
            {C : Type v} [DecidableEq C] (H : KCover G C (Fintype.card V)),
          1 ≤ Fintype.card V →
          2 * G.maxDegree < Fintype.card V →
          H.IsPlain →
          (∃ τ : C → C, Function.Involutive τ ∧ ∀ u v a b, H.bad u v a b → b = τ a) →
          ∃ f : V → C, H.IsInjectiveColoring f)) :=
  rfl

end LinearDP
