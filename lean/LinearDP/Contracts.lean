module

public import LinearDP.SpecGate

@[expose] public section

/-!
# Inter-Module Contracts

Defines the shared lightweight combinatorics types (slot groups, quota matroid
predicates, independence polynomial, closed neighborhoods) and the exact
`Prop`-valued module contracts organizing the four proof components:

- `LinearDP/Foundations.lean`: Quota matroid (Lemma 1), Rado's
  transversal criterion, Conditional cluster expansion (Lemma 2) + 4-clique
  bound, edgeless-graph SEDP, padding reductions, and KKX Example 5 lower bound.
- `LinearDP/GeneralDP.lean`: Board preparation (Section 3), switches
  and conditional avoidance (Section 4), four clique sums & rational table
  (Section 5) → Theorem 1 (`100Δ` EDP, `332Δ` SEDP, `200Δ` for `2km ≤ 3n`,
  `100Δ` injective for `1 ≤ n ≤ k`).
- `LinearDP/PlainAndDegOne.lean`: Block permutations for plain covers
  (`⌈1 + 256Δ/27⌉`, `10Δ` for `Δ ≥ 2`) and direct `Δ = 1, k ≥ 3` proof →
  Theorem 2.
- `LinearDP/BarriersAndInvolution.lean`: Exterior-degree obstruction,
  `C₄`-free inclusion–exclusion, affine plane prime-degree construction,
  high-girth Cayley graph construction, and complement maximum-matching
  constant-involution coloring → Theorem 3.
-/

namespace LinearDP.Contracts

open LinearDP.SpecGate

universe u v

/-! ## Shared Slot & Quota Matroid Definitions (Section 2) -/

/-- A distinguishable slot `(c, j)` for true color `c` and copy index `j : Fin m`. -/
abbrev Slot (C : Type) (m : ℕ) := C × Fin m

/-- The global group of `m` slots belonging to color `c`. -/
def colorGroup {C : Type} [DecidableEq C] (m : ℕ) (c : C) : Finset (Slot C m) :=
  Finset.univ.image (fun j : Fin m => (c, j))

/-- The finite set of colors whose full `m`-slot group is contained in `U`. -/
def fullGroups {C : Type} [DecidableEq C] (m : ℕ) (U : Finset (Slot C m)) : Finset C :=
  (U.image Prod.fst).filter (fun c => colorGroup m c ⊆ U)

/-- Number `F(U)` of complete color groups contained in slot set `U`. -/
def Fcount {C : Type} [DecidableEq C] (m : ℕ) (U : Finset (Slot C m)) : ℕ :=
  (fullGroups m U).card

/-- Quota-matroid independence: at most `r` complete color groups. -/
def QuotaIndep {C : Type} [DecidableEq C] (m r : ℕ) (U : Finset (Slot C m)) : Prop :=
  Fcount m U ≤ r

instance instDecidableQuotaIndep {C : Type} [DecidableEq C] (m r : ℕ) (U : Finset (Slot C m)) :
    Decidable (QuotaIndep m r U) :=
  inferInstanceAs (Decidable (Fcount m U ≤ r))

/-- Quota-matroid rank `ρ(U) = |U| - max(0, F(U) - r)`. -/
def quotaRank {C : Type} [DecidableEq C] (m r : ℕ) (U : Finset (Slot C m)) : ℕ :=
  U.card - (Fcount m U - r)

/-- All unused slots whose addition to `P` violates `QuotaIndep m r`
(valid for `m ≥ 2` and also empty for `m = 1, |P| < r`). -/
def allQuotaLoops {C : Type} [DecidableEq C] (m r : ℕ) (P : Finset (Slot C m)) :
    Finset (Slot C m) :=
  (((P.image Prod.fst) ×ˢ (Finset.univ : Finset (Fin m))) \ P).filter
    (fun e => ¬ QuotaIndep m r (insert e P))

/-! ## Shared Independence Polynomial & Closed Neighborhood Definitions (Section 4) -/

/-- Independence polynomial `Z(S) = ∑_{I ⊆ S indep} ∏_{i ∈ I} w_i` over `ℚ`. -/
def indepPoly {I : Type} [DecidableEq I] (adj : I → I → Prop) [DecidableRel adj]
    (w : I → ℚ) (S : Finset I) : ℚ :=
  (S.powerset.filter (fun J => ∀ x ∈ J, ∀ y ∈ J, x ≠ y → ¬ adj x y)).sum
    (fun J => J.prod w)

/-- Closed neighborhood `Γ⁺(i) = {j | j = i ∨ adj i j}` in `Finset.univ`. -/
def closedNhd {I : Type} [Fintype I] [DecidableEq I]
    (adj : I → I → Prop) [DecidableRel adj] (i : I) : Finset I :=
  Finset.univ.filter (fun j => j = i ∨ adj i j)

/-! ## Foundation Contracts (`Foundations`) -/

/-- **Foundation Contract A**: Lemma 1 (Quota matroid rank, loop count, loop closure)
and Rado's transversal criterion specialized to the quota matroid on `Slot ℕ m`. -/
def QuotaRadoContract : Prop :=
  -- (1) Basic independence & rank properties
  (∀ (m r : ℕ), QuotaIndep (C := ℕ) m r ∅) ∧
  (∀ (m r : ℕ) (U V : Finset (Slot ℕ m)), U ⊆ V → QuotaIndep m r V → QuotaIndep m r U) ∧
  (∀ (m r : ℕ) (U V : Finset (Slot ℕ m)), U ⊆ V → quotaRank m r U ≤ quotaRank m r V) ∧
  (∀ (m r : ℕ) (U : Finset (Slot ℕ m)), QuotaIndep m r U → quotaRank m r U = U.card) ∧
  -- (2) Rank lower bound `ρ(U) ≥ min(n, |U| - s)` (Eq. (1))
  (∀ (m k r : ℕ), 1 ≤ m → 1 ≤ k → 1 ≤ r → r ≤ k →
    ∀ U : Finset (Slot ℕ m),
      min ((m - 1) * k + r) (U.card - (k - r)) ≤ quotaRank m r U) ∧
  -- (3) Loop characterization, count `≤ s`, and closure (Lemma 1)
  (∀ (m k r : ℕ), 1 ≤ m → 1 ≤ k → 1 ≤ r → r ≤ k →
    ∀ P : Finset (Slot ℕ m), QuotaIndep m r P → P.card < (m - 1) * k + r →
      (∀ e : Slot ℕ m, e ∉ P → (¬ QuotaIndep m r (insert e P) ↔ e ∈ allQuotaLoops m r P)) ∧
      (allQuotaLoops m r P).card ≤ k - r ∧
      (∀ W : Finset (Slot ℕ m), P ⊆ W →
        quotaRank m r (W ∪ allQuotaLoops m r P) = quotaRank m r W)) ∧
  -- (4) Rado's transversal criterion for extending independent `P` (Eq. (2))
  (∀ (ι : Type) [DecidableEq ι] (m r : ℕ), 1 ≤ m →
    ∀ (V_rem : Finset ι) (P : Finset (Slot ℕ m)) (B : ι → Finset (Slot ℕ m)),
      QuotaIndep m r P →
      (∀ v ∈ V_rem, Disjoint P (B v)) →
      (∀ S ⊆ V_rem, P.card + S.card ≤ quotaRank m r (P ∪ S.biUnion B)) →
      ∃ f : ι → Slot ℕ m,
        Set.InjOn f (V_rem : Set ι) ∧
        (∀ v ∈ V_rem, f v ∈ B v) ∧
        QuotaIndep m r (P ∪ V_rem.image f))

/-- **Foundation Contract B**: Lemma 2 (Conditional cluster expansion over `ℚ`) and the
four-clique cover upper bound on the independence polynomial `Z(W)`. -/
def ClusterExpansionContract : Prop :=
  (∀ (Ω I : Type) [DecidableEq Ω] [Fintype I] [DecidableEq I]
      (Ω_set : Finset Ω) (adj : I → I → Prop) [DecidableRel adj]
      (ev : I → Ω → Prop) [∀ i, DecidablePred (ev i)]
      (p w : I → ℚ),
    Ω_set.Nonempty →
    (∀ i, ¬ adj i i) →
    (∀ i j, adj i j → adj j i) →
    (∀ i, 0 ≤ p i) →
    (∀ i, 0 < w i) →
    (∀ i : I, ∀ D : Finset I, Disjoint D (closedNhd adj i) →
      ((Ω_set.filter (fun ω => ev i ω ∧ ∀ j ∈ D, ¬ ev j ω)).card : ℚ) ≤
        p i * ((Ω_set.filter (fun ω => ∀ j ∈ D, ¬ ev j ω)).card : ℚ)) →
    (∀ i : I, p i * indepPoly adj w (closedNhd adj i) ≤ w i) →
    ∃ ω ∈ Ω_set, ∀ i : I, ¬ ev i ω) ∧
  (∀ (I : Type) [DecidableEq I] (adj : I → I → Prop) [DecidableRel adj]
      (w : I → ℚ) (W K₁ K₂ K₃ K₄ : Finset I),
    (∀ i, 0 ≤ w i) →
    W ⊆ K₁ ∪ K₂ ∪ K₃ ∪ K₄ →
    (∀ x ∈ K₁, ∀ y ∈ K₁, x ≠ y → adj x y) →
    (∀ x ∈ K₂, ∀ y ∈ K₂, x ≠ y → adj x y) →
    (∀ x ∈ K₃, ∀ y ∈ K₃, x ≠ y → adj x y) →
    (∀ x ∈ K₄, ∀ y ∈ K₄, x ≠ y → adj x y) →
    indepPoly adj w W ≤
      (1 + K₁.sum w) * (1 + K₂.sum w) * (1 + K₃.sum w) * (1 + K₄.sum w))

/-- **Foundation Contract C**: Auxiliary reductions (edgeless SEDP, padding for `n < k`
and `N = mk`, and KKX Example 5 lower bound `2Δ + 1 ≤ g(Δ)`). -/
def AuxReductionsContract : Prop :=
  -- (1) Edgeless graphs are SEDP `k`-colorable for every `k ≥ 1`
  (∀ (n k : ℕ), 1 ≤ k → SEDPColorable (⊥ : SimpleGraph (Fin n)) k) ∧
  -- (2) KKX Example 5 lower bound: for every `Δ ≥ 1`, some graph with `maxDegree ≤ Δ`
  --     is not EDP `(2 * Δ)`-colorable
  (∀ Δ : ℕ, 1 ≤ Δ →
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.maxDegree ≤ Δ ∧ ¬ EDPColorable G (2 * Δ)) ∧
  -- (3) Padding `1 ≤ n < k` up to `k` vertices preserves maxDegree and yields SEDP
  (∀ (Δ n k : ℕ), 1 ≤ n → n ≤ k →
    (∀ (G' : SimpleGraph (Fin k)) [DecidableRel G'.Adj],
      G'.maxDegree ≤ Δ → SEDPColorable G' k) →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.maxDegree ≤ Δ → SEDPColorable G k) ∧
  -- (4) Padding `n` up to `N = cap n k * k` reduces EDP on `Fin n` to SEDP on `Fin N`
  (∀ (Δ n k : ℕ), 1 ≤ k →
    (∀ (G' : SimpleGraph (Fin (cap n k * k))) [DecidableRel G'.Adj],
      G'.maxDegree ≤ Δ → SEDPColorable G' k) →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.maxDegree ≤ Δ → EDPColorable G k)

/-! ## Core Theorem Output Contracts (`Fin n` / `ℕ` Core Statements) -/

/-- **Theorem 1 Core Contract**: Core `(Fin n, ℕ)` version of Theorem 1 upper bounds
(lifted in `MainTheorem` to universe-polymorphic `Theorem1Stmt`). -/
def Theorem1UpperFinNatStmt : Prop :=
  (∀ Δ k : ℕ, 1 ≤ Δ → 100 * Δ ≤ k →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.maxDegree ≤ Δ → EDPColorable G k) ∧
  (∀ Δ k : ℕ, 1 ≤ Δ → 332 * Δ ≤ k →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.maxDegree ≤ Δ → SEDPColorable G k) ∧
  (∀ Δ k : ℕ, 1 ≤ Δ → 200 * Δ ≤ k →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.maxDegree ≤ Δ → 2 * k * cap n k ≤ 3 * n → SEDPColorable G k)

/-- **Theorem 2 Core Contract**: Core `(Fin n, ℕ)` version of Theorem 2
(lifted in `MainTheorem` to universe-polymorphic `Theorem2Stmt`). -/
def Theorem2FinNatStmt : Prop :=
  (∀ Δ k : ℕ, 1 ≤ Δ → Nat.ceil ((1 : ℚ) + (256 : ℚ) * (Δ : ℚ) / 27) ≤ k →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.maxDegree ≤ Δ →
      ∀ H : KCover G ℕ k, H.IsPlain →
        ∃ f : Fin n → ℕ, H.IsStronglyEquitableColoring f) ∧
  (∀ k : ℕ, 3 ≤ k →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.maxDegree ≤ 1 → SEDPColorable G k)

/-- **Theorem 3 Core Contract**: Core `Fin n` version of Theorem 3
(lifted in `MainTheorem` to universe-polymorphic `Theorem3Stmt`). -/
def Theorem3FinStmt : Prop :=
  (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (Δ k b : ℕ),
    IsC4Free G →
    G.IsRegularOfDegree Δ →
    2 * k ≤ n →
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
  (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (H : KCover G (Fin n) n),
    1 ≤ n →
    2 * G.maxDegree < n →
    H.IsPlain →
    (∃ τ : Fin n → Fin n, Function.Involutive τ ∧ ∀ u v a b, H.bad u v a b → b = τ a) →
    ∃ f : Fin n → Fin n, H.IsInjectiveColoring f)

/-! ## Spec-Gate Assembly Lemmas (Lifting Core Statements to Theorems 1–3) -/

lemma theorem1_of_contracts (hAux : AuxReductionsContract) (hThm1 : Theorem1UpperFinNatStmt) :
    Theorem1Stmt.{u, v} := by
  rcases hAux with ⟨_, hKKX, _, _⟩
  rcases hThm1 with ⟨hEDP100, hSEDP332, hSEDP200⟩
  have hHasEDP100 : ∀ Δ, 1 ≤ Δ → HasEDPFrom Δ (100 * Δ) :=
    fun Δ hΔ k hk n G _ hdeg => hEDP100 Δ k hΔ hk n G hdeg
  have hHasSEDP332 : ∀ Δ, 1 ≤ Δ → HasSEDPFrom Δ (332 * Δ) :=
    fun Δ hΔ k hk n G _ hdeg => hSEDP332 Δ k hΔ hk n G hdeg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Δ hΔ
    have hneE : {k₀ : ℕ | HasEDPFrom Δ k₀}.Nonempty := ⟨100 * Δ, hHasEDP100 Δ hΔ⟩
    have hneS : {k₀ : ℕ | HasSEDPFrom Δ k₀}.Nonempty := ⟨332 * Δ, hHasSEDP332 Δ hΔ⟩
    have hg_mem : HasEDPFrom Δ (gThreshold Δ) := Nat.sInf_mem hneE
    have hgse_mem : HasSEDPFrom Δ (gSeThreshold Δ) := Nat.sInf_mem hneS
    have hg_le : gThreshold Δ ≤ 100 * Δ := Nat.sInf_le (hHasEDP100 Δ hΔ)
    have hgse_le : gSeThreshold Δ ≤ 332 * Δ := Nat.sInf_le (hHasSEDP332 Δ hΔ)
    have hg_le_gse : gThreshold Δ ≤ gSeThreshold Δ :=
      Nat.sInf_le hgse_mem.toHasEDPFrom
    have hg_ge : 2 * Δ + 1 ≤ gThreshold Δ := by
      by_contra hlt
      have hle : gThreshold Δ ≤ 2 * Δ := by omega
      obtain ⟨n, G, hdec, hdeg, hnot⟩ := hKKX Δ hΔ
      exact hnot (hg_mem (2 * Δ) hle n G hdeg)
    exact ⟨hg_ge, hg_le, hg_mem, hg_le_gse, hgse_le, hgse_mem⟩
  · intro Δ k hΔ hk V _ G _ hdeg C _ H
    exact (hasEDPFrom_iff_all_types.{u, v} Δ (100 * Δ)).mp (hHasEDP100 Δ hΔ) k hk G hdeg H
  · intro Δ k hΔ hk V _ G _ hdeg C _ H
    exact (hasSEDPFrom_iff_all_types.{u, v} Δ (332 * Δ)).mp (hHasSEDP332 Δ hΔ) k hk G hdeg H
  · intro Δ k hΔ hk V _ G _ hdeg hratio C _ H
    exact lift_twoHundredSEDP.{u, v} (hSEDP200 Δ k hΔ hk) G hdeg hratio H
  · intro Δ k hΔ hk V _ G _ hdeg hm3 C _ H
    have hkpos : 0 < k := by omega
    have hratio : 2 * k * cap (Fintype.card V) k ≤ 3 * Fintype.card V :=
      cap_ge_three_imp_two_thirds hkpos hm3
    exact lift_twoHundredSEDP.{u, v} (hSEDP200 Δ k hΔ hk) G hdeg hratio H
  · intro Δ k hΔ hk V _ G _ hdeg hn hnk C _ H
    obtain ⟨f, hf⟩ :=
      (hasEDPFrom_iff_all_types.{u, v} Δ (100 * Δ)).mp (hHasEDP100 Δ hΔ) k hk G hdeg H
    exact ⟨f, (H.isEquitableColoring_iff_injective_of_le f hn hnk).mp hf⟩

lemma theorem2_of_contracts (hThm2 : Theorem2FinNatStmt) : Theorem2Stmt.{u, v} := by
  rcases hThm2 with ⟨hPlain, hDeg1⟩
  have hPlainAll :
      ∀ Δ k : ℕ, 1 ≤ Δ → Nat.ceil ((1 : ℚ) + (256 : ℚ) * (Δ : ℚ) / 27) ≤ k →
        ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
          G.maxDegree ≤ Δ →
          ∀ {C : Type v} [DecidableEq C] (H : KCover G C k),
            H.IsPlain → ∃ f : V → C, H.IsStronglyEquitableColoring f := by
    intro Δ k hΔ hk V _ G _ hdeg C _ H hp
    exact lift_plainSEDP.{u, v} (hPlain Δ k hΔ hk) G hdeg H hp
  refine ⟨hPlainAll, ?_, ?_⟩
  · intro Δ k hΔ2 hk V _ G _ hdeg C _ H hp
    have hΔ1 : 1 ≤ Δ := by omega
    have hceil : Nat.ceil ((1 : ℚ) + (256 : ℚ) * (Δ : ℚ) / 27) ≤ k := by
      rw [Nat.ceil_le]
      have hΔq : (2 : ℚ) ≤ (Δ : ℚ) := by exact_mod_cast hΔ2
      have hkq : (10 : ℚ) * (Δ : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
      linarith
    exact hPlainAll Δ k hΔ1 hceil G hdeg H hp
  · intro k hk V _ G _ hdeg C _ H
    have hHas : HasSEDPFrom 1 3 := fun k' hk' n G' _ hdeg' => hDeg1 k' hk' n G' hdeg'
    exact (hasSEDPFrom_iff_all_types.{u, v} 1 3).mp hHas k hk G hdeg H

lemma theorem3_of_contracts (hThm3 : Theorem3FinStmt) : Theorem3Stmt.{u, v} := by
  rcases hThm3 with ⟨hC4, hPrime, hGirth, hInv⟩
  refine ⟨?_, hPrime, hGirth, lift_constInvolution.{u, v} hInv⟩
  intro V _ _ G _ Δ k b hC4G hreg hcard hb hbk hineq
  classical
  let n := Fintype.card V
  let G' := G.overFin (rfl : Fintype.card V = n)
  let iso : G ≃g G' := G.overFinIso (rfl : Fintype.card V = n)
  have hC4' : IsC4Free G' := by
    intro a p hp hlen
    have hp' : (p.map iso.symm.toHom).IsCycle := hp.map iso.symm.injective
    have hlen' : (p.map iso.symm.toHom).length = 4 := by
      simpa using hlen
    exact hC4G (p.map iso.symm.toHom) hp' hlen'
  have hreg' : G'.IsRegularOfDegree Δ := by
    intro w
    have hdeg_eq : G'.degree w = G.degree (iso.symm w) := by
      simp [SimpleGraph.Iso.degree_eq]
    rw [hdeg_eq]
    exact hreg (iso.symm w)
  exact lift_hasExteriorObstruction iso (hC4 n G' Δ k b hC4' hreg' hcard hb hbk hineq)

end LinearDP.Contracts
