module

public import LinearDP.SpecGate
public import LinearDP.Contracts
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Plain `k`-Covers via Independent Block Permutations (Section 6)

Proves the plain-cover half of Theorem 2: every plain `k`-cover of a finite simple
graph with `maxDegree ≤ Δ` (`Δ ≥ 1`) admits a strongly equitable coloring whenever
`k ≥ ⌈1 + 256Δ/27⌉`.
-/

namespace LinearDP.PlainAndDegOne.PlainCover

open LinearDP.SpecGate
open LinearDP.Contracts

section Core

variable {Δ k n : ℕ}

/-- Trivial strongly equitable coloring on the empty graph `Fin 0`. -/
lemma plain_sedp_zero (G : SimpleGraph (Fin 0)) [DecidableRel G.Adj]
    (H : KCover G ℕ k) :
    ∃ f : Fin 0 → ℕ, H.IsStronglyEquitableColoring f := by
  refine ⟨Fin.elim0, ⟨⟨fun v => v.elim0, fun u => u.elim0⟩, fun c => ?_⟩, ?_⟩
  · have hemp : KCover.colorClass (Fin.elim0 : Fin 0 → ℕ) c = ∅ := by
      ext v
      exact v.elim0
    simp [hemp]
  · have hemp : KCover.fullColors k (Fin.elim0 : Fin 0 → ℕ) = ∅ := by
      ext c
      simp [KCover.fullColors]
    simp [hemp]

/-- Coordinate map placing each real vertex `v : Fin n` into block `v / k : Fin m`
and slot-within-block `v % k : Fin k`, where `m = cap n k`. -/
def blockPos {n k : ℕ} (hk : 0 < k) (v : Fin n) : Fin (cap n k) × Fin k :=
  (⟨v.val / k, by
      have hle : n ≤ cap n k * k := cap_mul_ge (n := n) hk
      exact (Nat.div_lt_iff_lt_mul hk).2 (lt_of_lt_of_le v.isLt hle)⟩,
   ⟨v.val % k, Nat.mod_lt v.val hk⟩)

lemma blockPos_injective {n k : ℕ} (hk : 0 < k) :
    Function.Injective (blockPos (n := n) hk) := by
  intro u v huv
  have h1 : u.val / k = v.val / k := congrArg (fun p => p.1.val) huv
  have h2 : u.val % k = v.val % k := congrArg (fun p => p.2.val) huv
  apply Fin.ext
  have hu := Nat.div_add_mod u.val k
  have hv := Nat.div_add_mod v.val k
  rw [← hu, ← hv, h1, h2]

/-- Atoms for a plain `k`-cover reindexed by `palette : Fin k → ℕ`:
each genuine undirected edge `{u, v}` (`u < v`) and matched pair `(c₁, c₂)`
compatible with block injectivity yields one atom. -/
structure PlainAtom {n k : ℕ} (hk : 0 < k) (G : SimpleGraph (Fin n))
    (H : KCover G ℕ k) (palette : Fin k → ℕ) where
  u : Fin n
  v : Fin n
  c₁ : Fin k
  c₂ : Fin k
  hlt : u < v
  hadj : G.Adj u v
  hbad : H.bad u v (palette c₁) (palette c₂)
  hcompat : (blockPos hk u).1 = (blockPos hk v).1 → c₁ ≠ c₂

namespace PlainAtom

variable {hk : 0 < k} {G : SimpleGraph (Fin n)} {H : KCover G ℕ k} {palette : Fin k → ℕ}

lemma ext_fields {E₁ E₂ : PlainAtom hk G H palette}
    (hu : E₁.u = E₂.u) (hv : E₁.v = E₂.v) (hc₁ : E₁.c₁ = E₂.c₁) (hc₂ : E₁.c₂ = E₂.c₂) :
    E₁ = E₂ := by
  cases E₁
  cases E₂
  simp only at hu hv hc₁ hc₂
  subst hu hv hc₁ hc₂
  rfl

/-- Encode an atom as a 4-tuple for automatic `Fintype` and `DecidableEq`. -/
def toTuple (E : PlainAtom hk G H palette) : Fin n × Fin n × Fin k × Fin k :=
  (E.u, E.v, E.c₁, E.c₂)

lemma toTuple_injective : Function.Injective (toTuple (hk := hk) (G := G) (H := H) (palette := palette)) := by
  intro E₁ E₂ h
  simp only [toTuple, Prod.mk.injEq] at h
  exact ext_fields h.1 h.2.1 h.2.2.1 h.2.2.2

/-- First block-slot `((pos u).1, c₁)` of an atom. -/
def slot₁ (E : PlainAtom hk G H palette) : Fin (cap n k) × Fin k :=
  ((blockPos hk E.u).1, E.c₁)

/-- Second block-slot `((pos v).1, c₂)` of an atom. -/
def slot₂ (E : PlainAtom hk G H palette) : Fin (cap n k) × Fin k :=
  ((blockPos hk E.v).1, E.c₂)

lemma u_ne_v (E : PlainAtom hk G H palette) : E.u ≠ E.v :=
  ne_of_lt E.hlt

lemma slot₁_ne_slot₂ (E : PlainAtom hk G H palette) : E.slot₁ ≠ E.slot₂ := by
  intro h
  have hblk : (blockPos hk E.u).1 = (blockPos hk E.v).1 := by
    simpa [slot₁, slot₂] using congrArg Prod.fst h
  have hcol : E.c₁ = E.c₂ := by
    simpa [slot₁, slot₂] using congrArg Prod.snd h
  exact E.hcompat hblk hcol

/-- Two atoms share a row or a block-slot. -/
def sharesResource (E₁ E₂ : PlainAtom hk G H palette) : Prop :=
  E₁.u = E₂.u ∨ E₁.u = E₂.v ∨ E₁.v = E₂.u ∨ E₁.v = E₂.v ∨
  E₁.slot₁ = E₂.slot₁ ∨ E₁.slot₁ = E₂.slot₂ ∨ E₁.slot₂ = E₂.slot₁ ∨ E₁.slot₂ = E₂.slot₂

/-- Dependency graph adjacency: distinct atoms sharing a row or a block-slot. -/
def adj (E₁ E₂ : PlainAtom hk G H palette) : Prop :=
  E₁ ≠ E₂ ∧ sharesResource E₁ E₂

lemma adj_irrefl (E : PlainAtom hk G H palette) : ¬ adj E E :=
  fun h => h.1 rfl

lemma adj_symm (E₁ E₂ : PlainAtom hk G H palette) (h : adj E₁ E₂) : adj E₂ E₁ := by
  refine ⟨h.1.symm, ?_⟩
  rcases h.2 with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact Or.inl h1.symm
  · exact Or.inr (Or.inr (Or.inl h2.symm))
  · exact Or.inr (Or.inl h3.symm)
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4.symm)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5.symm))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6.symm))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7.symm)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h8.symm))))))

/-- Bad event of atom `E` on a block-permutation tuple `ω : Fin (cap n k) → Equiv.Perm (Fin k)`. -/
def ev (E : PlainAtom hk G H palette) (ω : Fin (cap n k) → Equiv.Perm (Fin k)) : Prop :=
  ω (blockPos hk E.u).1 (blockPos hk E.u).2 = E.c₁ ∧
  ω (blockPos hk E.v).1 (blockPos hk E.v).2 = E.c₂

end PlainAtom

/-- Internal swap switch (same block `j₁ = j₂`): first swap `i₁` with `x ≠ i₂`,
then swap `i₂` with `y`. -/
def switchInternal {m k : ℕ} (j : Fin m) (i₁ i₂ x y : Fin k)
    (ω : Fin m → Equiv.Perm (Fin k)) : Fin m → Equiv.Perm (Fin k) :=
  Function.update ω j ((ω j * Equiv.swap i₁ x) * Equiv.swap i₂ y)

/-- Cross-block swap switch (`j₁ ≠ j₂`): swap `i₁` with `x` in block `j₁`,
and `i₂` with `y` in block `j₂`. -/
def switchCross {m k : ℕ} (j₁ j₂ : Fin m) (i₁ i₂ x y : Fin k)
    (ω : Fin m → Equiv.Perm (Fin k)) : Fin m → Equiv.Perm (Fin k) :=
  Function.update (Function.update ω j₁ (ω j₁ * Equiv.swap i₁ x))
    j₂ (ω j₂ * Equiv.swap i₂ y)

lemma switchInternal_eval_other {m k : ℕ} (j : Fin m) (i₁ i₂ c₁ c₂ x y : Fin k)
    (hi : i₁ ≠ i₂) (hx : x ≠ i₂)
    (ω : Fin m → Equiv.Perm (Fin k))
    (h1 : ω j i₁ = c₁) (h2 : ω j i₂ = c₂)
    {jw : Fin m} {iw c : Fin k}
    (hrow : (jw, iw) ≠ (j, i₁) ∧ (jw, iw) ≠ (j, i₂))
    (hslot : (jw, c) ≠ (j, c₁) ∧ (jw, c) ≠ (j, c₂))
    (heval : switchInternal j i₁ i₂ x y ω jw iw = c) :
    ω jw iw = c := by
  by_cases hjb : jw = j
  · subst hjb
    have hiw1 : iw ≠ i₁ := fun h => hrow.1 (by simp [h])
    have hiw2 : iw ≠ i₂ := fun h => hrow.2 (by simp [h])
    have hc1 : c ≠ c₁ := fun h => hslot.1 (by simp [h])
    have hc2 : c ≠ c₂ := fun h => hslot.2 (by simp [h])
    simp only [switchInternal, Function.update_self, Equiv.Perm.mul_apply] at heval
    have hiwy : iw ≠ y := by
      intro hy
      subst hy
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hi.symm hx.symm, h2] at heval
      exact hc2 heval.symm
    rw [Equiv.swap_apply_of_ne_of_ne hiw2 hiwy] at heval
    have hiwx : iw ≠ x := by
      intro hx'
      subst hx'
      rw [Equiv.swap_apply_right, h1] at heval
      exact hc1 heval.symm
    rw [Equiv.swap_apply_of_ne_of_ne hiw1 hiwx] at heval
    exact heval
  · simpa [switchInternal, Function.update_of_ne hjb] using heval

lemma switchCross_eval_other {m k : ℕ} (j₁ j₂ : Fin m) (hj : j₁ ≠ j₂)
    (i₁ i₂ c₁ c₂ x y : Fin k)
    (ω : Fin m → Equiv.Perm (Fin k))
    (h1 : ω j₁ i₁ = c₁) (h2 : ω j₂ i₂ = c₂)
    {jw : Fin m} {iw c : Fin k}
    (hrow : (jw, iw) ≠ (j₁, i₁) ∧ (jw, iw) ≠ (j₂, i₂))
    (hslot : (jw, c) ≠ (j₁, c₁) ∧ (jw, c) ≠ (j₂, c₂))
    (heval : switchCross j₁ j₂ i₁ i₂ x y ω jw iw = c) :
    ω jw iw = c := by
  by_cases hjb2 : jw = j₂
  · subst hjb2
    have hiw2 : iw ≠ i₂ := fun h => hrow.2 (by simp [h])
    have hc2 : c ≠ c₂ := fun h => hslot.2 (by simp [h])
    simp only [switchCross, Function.update_self, Equiv.Perm.mul_apply] at heval
    have hiwy : iw ≠ y := by
      intro hy
      subst hy
      rw [Equiv.swap_apply_right, h2] at heval
      exact hc2 heval.symm
    rw [Equiv.swap_apply_of_ne_of_ne hiw2 hiwy] at heval
    exact heval
  · by_cases hjb1 : jw = j₁
    · subst hjb1
      have hiw1 : iw ≠ i₁ := fun h => hrow.1 (by simp [h])
      have hc1 : c ≠ c₁ := fun h => hslot.1 (by simp [h])
      simp only [switchCross, Function.update_of_ne hj, Function.update_self,
        Equiv.Perm.mul_apply] at heval
      have hiwx : iw ≠ x := by
        intro hx
        subst hx
        rw [Equiv.swap_apply_right, h1] at heval
        exact hc1 heval.symm
      rw [Equiv.swap_apply_of_ne_of_ne hiw1 hiwx] at heval
      exact heval
    · simpa [switchCross, Function.update_of_ne hjb2, Function.update_of_ne hjb1] using heval

/-- Conditional probability bound `|E ∩ Ω₀| ≤ (1 / (k * (k - 1))) * |Ω₀|`
via 2-step reversible swap switches. -/
lemma plain_cond_bound {hk : 0 < k} (hk2 : 2 ≤ k)
    {G : SimpleGraph (Fin n)} {H : KCover G ℕ k} {palette : Fin k → ℕ}
    [Fintype (PlainAtom hk G H palette)] [DecidableEq (PlainAtom hk G H palette)]
    [DecidableRel (PlainAtom.adj (hk := hk) (G := G) (H := H) (palette := palette))]
    [∀ E : PlainAtom hk G H palette, DecidablePred E.ev]
    (E : PlainAtom hk G H palette) (D : Finset (PlainAtom hk G H palette))
    (hdisj : Disjoint D (closedNhd PlainAtom.adj E)) :
    (((Finset.univ.filter (fun ω : Fin (cap n k) → Equiv.Perm (Fin k) =>
        E.ev ω ∧ ∀ F ∈ D, ¬ F.ev ω)).card : ℚ)) ≤
      (1 / ((k : ℚ) * ((k : ℚ) - 1))) *
      (((Finset.univ.filter (fun ω : Fin (cap n k) → Equiv.Perm (Fin k) =>
        ∀ F ∈ D, ¬ F.ev ω)).card : ℚ)) := by
  classical
  let Ω₀ : Finset (Fin (cap n k) → Equiv.Perm (Fin k)) :=
    Finset.univ.filter (fun ω => ∀ F ∈ D, ¬ F.ev ω)
  let ΩE : Finset (Fin (cap n k) → Equiv.Perm (Fin k)) :=
    Finset.univ.filter (fun ω => E.ev ω ∧ ∀ F ∈ D, ¬ F.ev ω)
  have hnat : (k * (k - 1)) * ΩE.card ≤ Ω₀.card := by
    let j₁ := (blockPos hk E.u).1
    let i₁ := (blockPos hk E.u).2
    let j₂ := (blockPos hk E.v).1
    let i₂ := (blockPos hk E.v).2
    have hnot_share : ∀ F ∈ D, ¬ PlainAtom.sharesResource E F := by
      intro F hFD hsh
      have hnot_mem : F ∉ closedNhd PlainAtom.adj E := Finset.disjoint_left.mp hdisj hFD
      rw [closedNhd, Finset.mem_filter] at hnot_mem
      apply hnot_mem
      refine ⟨Finset.mem_univ F, ?_⟩
      by_cases hFE : F = E
      · exact Or.inl hFE
      · exact Or.inr ⟨Ne.symm hFE, hsh⟩
    by_cases hblk : j₁ = j₂
    · -- Internal atom: `j₁ = j₂`, `i₁ ≠ i₂`
      have hi : i₁ ≠ i₂ := by
        intro heq
        have hpos : blockPos hk E.u = blockPos hk E.v := Prod.ext hblk heq
        exact E.u_ne_v (blockPos_injective hk hpos)
      let C : Finset (Fin k × Fin k) :=
        (Finset.univ.erase i₂) ×ˢ (Finset.univ : Finset (Fin k))
      have hCcard : C.card = k * (k - 1) := by
        rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ i₂),
          Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
      have hprod_card : (ΩE ×ˢ C).card = (k * (k - 1)) * ΩE.card := by
        rw [Finset.card_product, hCcard, Nat.mul_comm]
      rw [← hprod_card]
      refine Finset.card_le_card_of_injOn
        (fun p : (Fin (cap n k) → Equiv.Perm (Fin k)) × (Fin k × Fin k) =>
          switchInternal j₁ i₁ i₂ p.2.1 p.2.2 p.1) ?_ ?_
      · rintro ⟨ω, x, y⟩ hp
        simp only [Finset.mem_coe, Finset.mem_product, ΩE, C, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_erase] at hp
        rcases hp with ⟨⟨hEω, hDω⟩, ⟨hx, _⟩, _⟩
        simp only [Finset.mem_coe, Ω₀, Finset.mem_filter, Finset.mem_univ, true_and]
        intro F hFD hFω'
        have hns := hnot_share F hFD
        have h1 : ω j₁ i₁ = E.c₁ := hEω.1
        have h2 : ω j₁ i₂ = E.c₂ := by simpa [j₁, i₂, hblk] using hEω.2
        have hFu_row : blockPos hk F.u ≠ (j₁, i₁) ∧ blockPos hk F.u ≠ (j₁, i₂) := by
          constructor
          · intro h
            have : F.u = E.u := blockPos_injective hk h
            exact hns (Or.inl this.symm)
          · intro h
            have hposv : blockPos hk E.v = (j₁, i₂) := Prod.ext hblk.symm rfl
            have : F.u = E.v := blockPos_injective hk (h.trans hposv.symm)
            exact hns (Or.inr (Or.inr (Or.inl this.symm)))
        have hFv_row : blockPos hk F.v ≠ (j₁, i₁) ∧ blockPos hk F.v ≠ (j₁, i₂) := by
          constructor
          · intro h
            have : F.v = E.u := blockPos_injective hk h
            exact hns (Or.inr (Or.inl this.symm))
          · intro h
            have hposv : blockPos hk E.v = (j₁, i₂) := Prod.ext hblk.symm rfl
            have : F.v = E.v := blockPos_injective hk (h.trans hposv.symm)
            exact hns (Or.inr (Or.inr (Or.inr (Or.inl this.symm))))
        have hFu_slot : F.slot₁ ≠ (j₁, E.c₁) ∧ F.slot₁ ≠ (j₁, E.c₂) := by
          constructor
          · intro h
            exact hns (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.symm)))))
          · intro h
            have hs2 : E.slot₂ = (j₁, E.c₂) := Prod.ext hblk.symm rfl
            exact hns (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hs2.trans h.symm))))))))
        have hFv_slot : F.slot₂ ≠ (j₁, E.c₁) ∧ F.slot₂ ≠ (j₁, E.c₂) := by
          constructor
          · intro h
            exact hns (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.symm))))))
          · intro h
            have hs2 : E.slot₂ = (j₁, E.c₂) := Prod.ext hblk.symm rfl
            exact hns (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hs2.trans h.symm))))))))
        have hFu : ω (blockPos hk F.u).1 (blockPos hk F.u).2 = F.c₁ :=
          switchInternal_eval_other j₁ i₁ i₂ E.c₁ E.c₂ x y hi hx ω h1 h2 hFu_row hFu_slot hFω'.1
        have hFv : ω (blockPos hk F.v).1 (blockPos hk F.v).2 = F.c₂ :=
          switchInternal_eval_other j₁ i₁ i₂ E.c₁ E.c₂ x y hi hx ω h1 h2 hFv_row hFv_slot hFω'.2
        exact hDω F hFD ⟨hFu, hFv⟩
      · rintro ⟨ω₁, x₁, y₁⟩ hp₁ ⟨ω₂, x₂, y₂⟩ hp₂ heq
        simp only [Finset.mem_coe, Finset.mem_product, ΩE, C, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_erase] at hp₁ hp₂
        rcases hp₁ with ⟨⟨hE₁, _⟩, ⟨hx₁, _⟩, _⟩
        rcases hp₂ with ⟨⟨hE₂, _⟩, ⟨hx₂, _⟩, _⟩
        have h1₁ : ω₁ j₁ i₁ = E.c₁ := hE₁.1
        have h2₁ : ω₁ j₁ i₂ = E.c₂ := by simpa [j₁, i₂, hblk] using hE₁.2
        have h1₂ : ω₂ j₁ i₁ = E.c₁ := hE₂.1
        have h2₂ : ω₂ j₁ i₂ = E.c₂ := by simpa [j₁, i₂, hblk] using hE₂.2
        have hperm : (ω₁ j₁ * Equiv.swap i₁ x₁) * Equiv.swap i₂ y₁ =
            (ω₂ j₁ * Equiv.swap i₁ x₂) * Equiv.swap i₂ y₂ := by
          have := congrFun heq j₁
          simpa [switchInternal] using this
        have hy_eq : y₁ = y₂ := by
          have hL : ((ω₁ j₁ * Equiv.swap i₁ x₁) * Equiv.swap i₂ y₁) y₁ = E.c₂ := by
            simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hi.symm hx₁.symm, h2₁]
          have hR : ((ω₂ j₁ * Equiv.swap i₁ x₂) * Equiv.swap i₂ y₂) y₂ = E.c₂ := by
            simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hi.symm hx₂.symm, h2₂]
          rw [hperm] at hL
          exact ((ω₂ j₁ * Equiv.swap i₁ x₂) * Equiv.swap i₂ y₂).injective (hL.trans hR.symm)
        subst hy_eq
        have hperm1 : ω₁ j₁ * Equiv.swap i₁ x₁ = ω₂ j₁ * Equiv.swap i₁ x₂ :=
          mul_right_cancel hperm
        have hx_eq : x₁ = x₂ := by
          have hL : (ω₁ j₁ * Equiv.swap i₁ x₁) x₁ = E.c₁ := by
            simp [Equiv.Perm.mul_apply, h1₁]
          have hR : (ω₂ j₁ * Equiv.swap i₁ x₂) x₂ = E.c₁ := by
            simp [Equiv.Perm.mul_apply, h1₂]
          rw [hperm1] at hL
          exact (ω₂ j₁ * Equiv.swap i₁ x₂).injective (hL.trans hR.symm)
        subst hx_eq
        have hωj : ω₁ j₁ = ω₂ j₁ := mul_right_cancel hperm1
        have hω : ω₁ = ω₂ := by
          funext j
          by_cases hj : j = j₁
          · subst hj; exact hωj
          · have := congrFun heq j
            simpa [switchInternal, Function.update_of_ne hj] using this
        subst hω
        rfl
    · -- Cross-block atom: `j₁ ≠ j₂`
      let C : Finset (Fin k × Fin k) :=
        (Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k))
      have hCcard : C.card = k * k := by
        simp [C]
      have hle_mul : (k * (k - 1)) * ΩE.card ≤ (ΩE ×ˢ C).card := by
        rw [Finset.card_product, hCcard, Nat.mul_comm (k * (k - 1)) ΩE.card]
        exact Nat.mul_le_mul_left ΩE.card (Nat.mul_le_mul_left k (Nat.sub_le k 1))
      refine hle_mul.trans ?_
      refine Finset.card_le_card_of_injOn
        (fun p : (Fin (cap n k) → Equiv.Perm (Fin k)) × (Fin k × Fin k) =>
          switchCross j₁ j₂ i₁ i₂ p.2.1 p.2.2 p.1) ?_ ?_
      · rintro ⟨ω, x, y⟩ hp
        simp only [Finset.mem_coe, Finset.mem_product, ΩE, C, Finset.mem_filter,
          Finset.mem_univ, true_and] at hp
        rcases hp with ⟨⟨hEω, hDω⟩, _⟩
        simp only [Finset.mem_coe, Ω₀, Finset.mem_filter, Finset.mem_univ, true_and]
        intro F hFD hFω'
        have hns := hnot_share F hFD
        have hFu_row : blockPos hk F.u ≠ (j₁, i₁) ∧ blockPos hk F.u ≠ (j₂, i₂) := by
          constructor
          · intro h
            exact hns (Or.inl (blockPos_injective hk h).symm)
          · intro h
            exact hns (Or.inr (Or.inr (Or.inl (blockPos_injective hk h).symm)))
        have hFv_row : blockPos hk F.v ≠ (j₁, i₁) ∧ blockPos hk F.v ≠ (j₂, i₂) := by
          constructor
          · intro h
            exact hns (Or.inr (Or.inl (blockPos_injective hk h).symm))
          · intro h
            exact hns (Or.inr (Or.inr (Or.inr (Or.inl (blockPos_injective hk h).symm))))
        have hFu_slot : F.slot₁ ≠ (j₁, E.c₁) ∧ F.slot₁ ≠ (j₂, E.c₂) := by
          constructor
          · intro h; exact hns (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.symm)))))
          · intro h; exact hns (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.symm)))))))
        have hFv_slot : F.slot₂ ≠ (j₁, E.c₁) ∧ F.slot₂ ≠ (j₂, E.c₂) := by
          constructor
          · intro h; exact hns (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.symm))))))
          · intro h; exact hns (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h.symm)))))))
        have hFu : ω (blockPos hk F.u).1 (blockPos hk F.u).2 = F.c₁ :=
          switchCross_eval_other j₁ j₂ hblk i₁ i₂ E.c₁ E.c₂ x y ω hEω.1 hEω.2 hFu_row hFu_slot hFω'.1
        have hFv : ω (blockPos hk F.v).1 (blockPos hk F.v).2 = F.c₂ :=
          switchCross_eval_other j₁ j₂ hblk i₁ i₂ E.c₁ E.c₂ x y ω hEω.1 hEω.2 hFv_row hFv_slot hFω'.2
        exact hDω F hFD ⟨hFu, hFv⟩
      · rintro ⟨ω₁, x₁, y₁⟩ hp₁ ⟨ω₂, x₂, y₂⟩ hp₂ heq
        simp only [Finset.mem_coe, Finset.mem_product, ΩE, C, Finset.mem_filter,
          Finset.mem_univ, true_and] at hp₁ hp₂
        rcases hp₁ with ⟨⟨hE₁, _⟩, _⟩
        rcases hp₂ with ⟨⟨hE₂, _⟩, _⟩
        have hperm1 : ω₁ j₁ * Equiv.swap i₁ x₁ = ω₂ j₁ * Equiv.swap i₁ x₂ := by
          have := congrFun heq j₁
          simpa [switchCross, Function.update_of_ne hblk] using this
        have hperm2 : ω₁ j₂ * Equiv.swap i₂ y₁ = ω₂ j₂ * Equiv.swap i₂ y₂ := by
          have := congrFun heq j₂
          simpa [switchCross] using this
        have hx_eq : x₁ = x₂ := by
          have hL : (ω₁ j₁ * Equiv.swap i₁ x₁) x₁ = E.c₁ := by
            simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
            exact hE₁.1
          have hR : (ω₂ j₁ * Equiv.swap i₁ x₂) x₂ = E.c₁ := by
            simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
            exact hE₂.1
          rw [hperm1] at hL
          exact (ω₂ j₁ * Equiv.swap i₁ x₂).injective (hL.trans hR.symm)
        have hy_eq : y₁ = y₂ := by
          have hL : (ω₁ j₂ * Equiv.swap i₂ y₁) y₁ = E.c₂ := by
            simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
            exact hE₁.2
          have hR : (ω₂ j₂ * Equiv.swap i₂ y₂) y₂ = E.c₂ := by
            simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
            exact hE₂.2
          rw [hperm2] at hL
          exact (ω₂ j₂ * Equiv.swap i₂ y₂).injective (hL.trans hR.symm)
        subst hx_eq hy_eq
        have hω1 : ω₁ j₁ = ω₂ j₁ := mul_right_cancel hperm1
        have hω2 : ω₁ j₂ = ω₂ j₂ := mul_right_cancel hperm2
        have hω : ω₁ = ω₂ := by
          funext j
          by_cases hj2 : j = j₂
          · subst hj2; exact hω2
          · by_cases hj1 : j = j₁
            · subst hj1; exact hω1
            · have := congrFun heq j
              simpa [switchCross, Function.update_of_ne hj2, Function.update_of_ne hj1] using this
        subst hω
        rfl
  -- Convert the natural-number counting bound to `ℚ`
  have hkq : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk
  have hk1q : (0 : ℚ) < (k : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk2
    linarith
  have hden : (0 : ℚ) < (k : ℚ) * ((k : ℚ) - 1) := mul_pos hkq hk1q
  have hnatq : ((k : ℚ) * ((k : ℚ) - 1)) * (ΩE.card : ℚ) ≤ (Ω₀.card : ℚ) := by
    have h1 : ((k * (k - 1) * ΩE.card : ℕ) : ℚ) ≤ (Ω₀.card : ℚ) := by exact_mod_cast hnat
    have hcast : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := Nat.cast_sub (by omega)
    simpa [Nat.cast_mul, hcast] using h1
  have hmul : (ΩE.card : ℚ) ≤ (Ω₀.card : ℚ) / ((k : ℚ) * ((k : ℚ) - 1)) := by
    rw [le_div_iff₀ hden]
    linarith
  simpa [div_eq_mul_inv, one_mul, mul_comm] using hmul

/-- Row clique `K_row x` has at most `k * Δ` atoms. -/
lemma card_rowClique_le {hk : 0 < k} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hdeg : G.maxDegree ≤ Δ) {H : KCover G ℕ k} {palette : Fin k → ℕ}
    (hpal_inj : Function.Injective palette)
    [Fintype (PlainAtom hk G H palette)] [DecidableEq (PlainAtom hk G H palette)]
    (x : Fin n) :
    (Finset.univ.filter (fun E : PlainAtom hk G H palette => E.u = x ∨ E.v = x)).card ≤ k * Δ := by
  classical
  let K := Finset.univ.filter (fun E : PlainAtom hk G H palette => E.u = x ∨ E.v = x)
  have hle : K.card ≤ (G.neighborFinset x ×ˢ (Finset.univ : Finset (Fin k))).card := by
    refine Finset.card_le_card_of_injOn
      (fun E : PlainAtom hk G H palette =>
        if E.u = x then (E.v, E.c₁) else (E.u, E.c₂)) ?_ ?_
    · intro E hE
      have hEx : E.u = x ∨ E.v = x := (Finset.mem_filter.mp hE).2
      simp only [Finset.mem_coe, Finset.mem_product, SimpleGraph.mem_neighborFinset,
        Finset.mem_univ, and_true]
      by_cases hu : E.u = x
      · simp only [hu, ↓reduceIte]
        simpa [hu] using E.hadj
      · have hv : E.v = x := hEx.resolve_left hu
        simp only [hu, ↓reduceIte]
        simpa [hv] using E.hadj.symm
    · intro E₁ hE₁ E₂ hE₂ heq
      have hE₁x : E₁.u = x ∨ E₁.v = x := (Finset.mem_filter.mp hE₁).2
      have hE₂x : E₂.u = x ∨ E₂.v = x := (Finset.mem_filter.mp hE₂).2
      by_cases hu₁ : E₁.u = x
      · by_cases hu₂ : E₂.u = x
        · simp only [hu₁, hu₂, ↓reduceIte, Prod.mk.injEq] at heq
          have hv : E₁.v = E₂.v := heq.1
          have hc₁ : E₁.c₁ = E₂.c₁ := heq.2
          have hc₂ : E₁.c₂ = E₂.c₂ := by
            have hb₁ : H.bad x E₁.v (palette E₁.c₁) (palette E₁.c₂) := by simpa [hu₁] using E₁.hbad
            have hb₂ : H.bad x E₁.v (palette E₁.c₁) (palette E₂.c₂) := by
              simpa [hu₂, hv, hc₁] using E₂.hbad
            exact hpal_inj (H.bad_right_unique hb₁ hb₂)
          exact PlainAtom.ext_fields (hu₁.trans hu₂.symm) hv hc₁ hc₂
        · have hv₂ : E₂.v = x := hE₂x.resolve_left hu₂
          simp only [hu₁, hu₂, ↓reduceIte, Prod.mk.injEq] at heq
          have hlt₁ : x < E₁.v := hu₁ ▸ E₁.hlt
          have hlt₂ : E₂.u < x := hv₂ ▸ E₂.hlt
          rw [heq.1] at hlt₁
          exact (lt_asymm hlt₁ hlt₂).elim
      · have hv₁ : E₁.v = x := hE₁x.resolve_left hu₁
        by_cases hu₂ : E₂.u = x
        · simp only [hu₁, hu₂, ↓reduceIte, Prod.mk.injEq] at heq
          have hlt₁ : E₁.u < x := hv₁ ▸ E₁.hlt
          have hlt₂ : x < E₂.v := hu₂ ▸ E₂.hlt
          rw [heq.1] at hlt₁
          exact (lt_asymm hlt₂ hlt₁).elim
        · have hv₂ : E₂.v = x := hE₂x.resolve_left hu₂
          simp only [hu₁, hu₂, ↓reduceIte, Prod.mk.injEq] at heq
          have hu : E₁.u = E₂.u := heq.1
          have hc₂ : E₁.c₂ = E₂.c₂ := heq.2
          have hc₁ : E₁.c₁ = E₂.c₁ := by
            have hb₁ : H.bad E₁.u x (palette E₁.c₁) (palette E₁.c₂) := by simpa [hv₁] using E₁.hbad
            have hb₂ : H.bad E₁.u x (palette E₂.c₁) (palette E₁.c₂) := by
              simpa [hv₂, hu, hc₂] using E₂.hbad
            exact hpal_inj (H.bad_left_unique hb₁ hb₂)
          exact PlainAtom.ext_fields hu (hv₁.trans hv₂.symm) hc₁ hc₂
  refine hle.trans ?_
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin,
    SimpleGraph.card_neighborFinset_eq_degree, Nat.mul_comm]
  have hxdeg : G.degree x ≤ Δ := (G.degree_le_maxDegree x).trans hdeg
  exact Nat.mul_le_mul_left k hxdeg

/-- Block-slot clique `K_slot (j, c)` has at most `k * Δ` atoms. -/
lemma card_slotClique_le {hk : 0 < k} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hdeg : G.maxDegree ≤ Δ) {H : KCover G ℕ k} {palette : Fin k → ℕ}
    (hpal_inj : Function.Injective palette)
    [Fintype (PlainAtom hk G H palette)] [DecidableEq (PlainAtom hk G H palette)]
    (s : Fin (cap n k) × Fin k) :
    (Finset.univ.filter (fun E : PlainAtom hk G H palette => E.slot₁ = s ∨ E.slot₂ = s)).card ≤
      k * Δ := by
  classical
  let K := Finset.univ.filter (fun E : PlainAtom hk G H palette => E.slot₁ = s ∨ E.slot₂ = s)
  let B : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => (blockPos hk x).1 = s.1)
  have hBcard : B.card ≤ k := by
    have : B.card ≤ (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_le_card_of_injOn (fun x => (blockPos hk x).2)
        (fun _ _ => Finset.mem_univ _) ?_
      intro x hx y hy hxy
      have hx1 : (blockPos hk x).1 = s.1 := (Finset.mem_filter.mp hx).2
      have hy1 : (blockPos hk y).1 = s.1 := (Finset.mem_filter.mp hy).2
      exact blockPos_injective hk (Prod.ext (hx1.trans hy1.symm) hxy)
    simpa using this
  have hle : K.card ≤ (B.sigma (fun x => G.neighborFinset x)).card := by
    refine Finset.card_le_card_of_injOn
      (fun E : PlainAtom hk G H palette =>
        if E.slot₁ = s then (⟨E.u, E.v⟩ : Σ _ : Fin n, Fin n) else ⟨E.v, E.u⟩) ?_ ?_
    · intro E hE
      have hEs : E.slot₁ = s ∨ E.slot₂ = s := (Finset.mem_filter.mp hE).2
      simp only [Finset.mem_coe, Finset.mem_sigma, B, Finset.mem_filter, Finset.mem_univ,
        true_and, SimpleGraph.mem_neighborFinset]
      by_cases hs₁ : E.slot₁ = s
      · simp only [hs₁, ↓reduceIte]
        exact ⟨by simpa [PlainAtom.slot₁] using congrArg Prod.fst hs₁, E.hadj⟩
      · have hs₂ : E.slot₂ = s := hEs.resolve_left hs₁
        simp only [hs₁, ↓reduceIte]
        exact ⟨by simpa [PlainAtom.slot₂] using congrArg Prod.fst hs₂, E.hadj.symm⟩
    · intro E₁ hE₁ E₂ hE₂ heq
      have hE₁s : E₁.slot₁ = s ∨ E₁.slot₂ = s := (Finset.mem_filter.mp hE₁).2
      have hE₂s : E₂.slot₁ = s ∨ E₂.slot₂ = s := (Finset.mem_filter.mp hE₂).2
      by_cases hs₁ : E₁.slot₁ = s
      · by_cases hs₂ : E₂.slot₁ = s
        · simp only [hs₁, hs₂, ↓reduceIte, Sigma.mk.inj_iff, heq_eq_eq] at heq
          have hu : E₁.u = E₂.u := heq.1
          have hv : E₁.v = E₂.v := heq.2
          have hc₁ : E₁.c₁ = E₂.c₁ :=
            (congrArg Prod.snd hs₁).trans (congrArg Prod.snd hs₂).symm
          have hc₂ : E₁.c₂ = E₂.c₂ := by
            have hb₂ : H.bad E₁.u E₁.v (palette E₁.c₁) (palette E₂.c₂) := by
              simpa [hu, hv, hc₁] using E₂.hbad
            exact hpal_inj (H.bad_right_unique E₁.hbad hb₂)
          exact PlainAtom.ext_fields hu hv hc₁ hc₂
        · simp only [hs₁, hs₂, ↓reduceIte, Sigma.mk.inj_iff, heq_eq_eq] at heq
          have h1 : E₁.u < E₁.v := E₁.hlt
          have h2 : E₂.u < E₂.v := E₂.hlt
          rw [heq.1, heq.2] at h1
          exact (lt_asymm h1 h2).elim
      · have hs₁' : E₁.slot₂ = s := hE₁s.resolve_left hs₁
        by_cases hs₂ : E₂.slot₁ = s
        · simp only [hs₁, hs₂, ↓reduceIte, Sigma.mk.inj_iff, heq_eq_eq] at heq
          have h1 : E₁.u < E₁.v := E₁.hlt
          have h2 : E₂.u < E₂.v := E₂.hlt
          rw [← heq.1, ← heq.2] at h2
          exact (lt_asymm h1 h2).elim
        · have hs₂' : E₂.slot₂ = s := hE₂s.resolve_left hs₂
          simp only [hs₁, hs₂, ↓reduceIte, Sigma.mk.inj_iff, heq_eq_eq] at heq
          have hv : E₁.v = E₂.v := heq.1
          have hu : E₁.u = E₂.u := heq.2
          have hc₂ : E₁.c₂ = E₂.c₂ :=
            (congrArg Prod.snd hs₁').trans (congrArg Prod.snd hs₂').symm
          have hc₁ : E₁.c₁ = E₂.c₁ := by
            have hb₂ : H.bad E₁.u E₁.v (palette E₂.c₁) (palette E₁.c₂) := by
              simpa [hu, hv, hc₂] using E₂.hbad
            exact hpal_inj (H.bad_left_unique E₁.hbad hb₂)
          exact PlainAtom.ext_fields hu hv hc₁ hc₂
  refine hle.trans ?_
  rw [Finset.card_sigma]
  calc
    ∑ x ∈ B, (G.neighborFinset x).card
      ≤ ∑ _x ∈ B, Δ := Finset.sum_le_sum (fun x _ => by
          rw [SimpleGraph.card_neighborFinset_eq_degree]
          exact (G.degree_le_maxDegree x).trans hdeg)
    _ = B.card * Δ := by simp
    _ ≤ k * Δ := Nat.mul_le_mul_right Δ hBcard

/-- Main plain-cover theorem: every plain `k`-cover of a graph of maximum degree
at most `Δ ≥ 1` admits a strongly equitable coloring when `k ≥ ⌈1 + 256Δ/27⌉`. -/
theorem plain_sedp_theorem (hCE : ClusterExpansionContract)
    (Δ k : ℕ) (hΔ : 1 ≤ Δ) (hk_ceil : Nat.ceil ((1 : ℚ) + (256 : ℚ) * (Δ : ℚ) / 27) ≤ k)
    (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : G.maxDegree ≤ Δ) (H : KCover G ℕ k) (hplain : H.IsPlain) :
    ∃ f : Fin n → ℕ, H.IsStronglyEquitableColoring f := by
  classical
  -- Step 1: handle `n = 0` immediately
  by_cases hn0 : n = 0
  · subst hn0
    exact plain_sedp_zero G H
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  -- Step 2: rational and integer parameter inequalities
  have hkq_bound : (1 : ℚ) + (256 : ℚ) * (Δ : ℚ) / 27 ≤ (k : ℚ) :=
    Nat.ceil_le.mp hk_ceil
  have hΔq : (1 : ℚ) ≤ (Δ : ℚ) := by exact_mod_cast hΔ
  have hk2 : 2 ≤ k := by
    have : (2 : ℚ) ≤ (k : ℚ) := by linarith
    exact_mod_cast this
  have hk : 0 < k := by omega
  have hkq : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk
  have hk1q : (0 : ℚ) < (k : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk2
    linarith
  have hratio : (Δ : ℚ) / ((k : ℚ) - 1) ≤ 27 / 256 := by
    rw [div_le_iff₀ hk1q]
    linarith
  -- Step 3: reindex the common `k`-list to `Fin k`
  let v₀ : Fin n := ⟨0, hn⟩
  let L₀ : Finset ℕ := H.list v₀
  have hLcard : Fintype.card L₀ = k := by
    rw [Fintype.card_coe]
    exact H.list_card v₀
  let eL : L₀ ≃ Fin k := Fintype.equivFinOfCardEq hLcard
  let palette : Fin k → ℕ := fun c => (eL.symm c).1
  have hpal_mem : ∀ c : Fin k, palette c ∈ L₀ := fun c => (eL.symm c).2
  have hpal_inj : Function.Injective palette := by
    intro c₁ c₂ hc
    have hsub : eL.symm c₁ = eL.symm c₂ := Subtype.ext hc
    exact eL.symm.injective hsub
  have hlist_eq : ∀ v : Fin n, H.list v = L₀ := fun v => hplain v v₀
  -- Step 4: instantiate `Fintype` on `PlainAtom`
  let _instFintypeAtom : Fintype (PlainAtom hk G H palette) :=
    Fintype.ofInjective PlainAtom.toTuple PlainAtom.toTuple_injective
  -- Step 5: define `p` and `w` and apply `ClusterExpansionContract`
  let p : PlainAtom hk G H palette → ℚ := fun _ => 1 / ((k : ℚ) * ((k : ℚ) - 1))
  let w : PlainAtom hk G H palette → ℚ := fun E => (256 : ℚ) / 81 * p E
  have hp_pos : ∀ E, 0 < p E := fun _ => by
    dsimp [p]
    exact one_div_pos.mpr (mul_pos hkq hk1q)
  have hp_nonneg : ∀ E, 0 ≤ p E := fun E => le_of_lt (hp_pos E)
  have hw_pos : ∀ E, 0 < w E := fun E => by
    dsimp [w]
    exact mul_pos (by norm_num) (hp_pos E)
  have hw_nonneg : ∀ E, 0 ≤ w E := fun E => le_of_lt (hw_pos E)
  have hclique_sum_le : ∀ K : Finset (PlainAtom hk G H palette), K.card ≤ k * Δ →
      K.sum w ≤ 1 / 3 := by
    intro K hK
    have hKsum : K.sum w = (K.card : ℚ) * ((256 : ℚ) / 81 * (1 / ((k : ℚ) * ((k : ℚ) - 1)))) := by
      simp [w, p]
    rw [hKsum]
    have hKcardq : (K.card : ℚ) ≤ (k : ℚ) * (Δ : ℚ) := by exact_mod_cast hK
    have hfac_nonneg : (0 : ℚ) ≤ (256 : ℚ) / 81 * (1 / ((k : ℚ) * ((k : ℚ) - 1))) :=
      mul_nonneg (by norm_num) (le_of_lt (one_div_pos.mpr (mul_pos hkq hk1q)))
    calc
      (K.card : ℚ) * ((256 : ℚ) / 81 * (1 / ((k : ℚ) * ((k : ℚ) - 1))))
        ≤ ((k : ℚ) * (Δ : ℚ)) * ((256 : ℚ) / 81 * (1 / ((k : ℚ) * ((k : ℚ) - 1)))) :=
          mul_le_mul_of_nonneg_right hKcardq hfac_nonneg
      _ = (256 : ℚ) / 81 * ((Δ : ℚ) / ((k : ℚ) - 1)) := by
          field_simp [ne_of_gt hkq, ne_of_gt hk1q]
      _ ≤ (256 : ℚ) / 81 * (27 / 256) := mul_le_mul_of_nonneg_left hratio (by norm_num)
      _ = 1 / 3 := by norm_num
  have hCE_cond : ∀ E : PlainAtom hk G H palette,
      p E * indepPoly PlainAtom.adj w (closedNhd PlainAtom.adj E) ≤ w E := by
    intro E
    let K₁ := Finset.univ.filter (fun F : PlainAtom hk G H palette => F.u = E.u ∨ F.v = E.u)
    let K₂ := Finset.univ.filter (fun F : PlainAtom hk G H palette => F.u = E.v ∨ F.v = E.v)
    let K₃ := Finset.univ.filter (fun F : PlainAtom hk G H palette => F.slot₁ = E.slot₁ ∨ F.slot₂ = E.slot₁)
    let K₄ := Finset.univ.filter (fun F : PlainAtom hk G H palette => F.slot₁ = E.slot₂ ∨ F.slot₂ = E.slot₂)
    have hcov : closedNhd PlainAtom.adj E ⊆ K₁ ∪ K₂ ∪ K₃ ∪ K₄ := by
      intro F hF
      have hsh : PlainAtom.sharesResource E F := by
        rcases (Finset.mem_filter.mp hF).2 with rfl | hAdj
        · exact Or.inl rfl
        · exact hAdj.2
      simp only [Finset.mem_union, K₁, K₂, K₃, K₄, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hsh with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
      · exact Or.inl (Or.inl (Or.inl (Or.inl h1.symm)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h2.symm)))
      · exact Or.inl (Or.inl (Or.inr (Or.inl h3.symm)))
      · exact Or.inl (Or.inl (Or.inr (Or.inr h4.symm)))
      · exact Or.inl (Or.inr (Or.inl h5.symm))
      · exact Or.inl (Or.inr (Or.inr h6.symm))
      · exact Or.inr (Or.inl h7.symm)
      · exact Or.inr (Or.inr h8.symm)
    have hK₁_clq : ∀ x ∈ K₁, ∀ y ∈ K₁, x ≠ y → PlainAtom.adj x y := by
      intro x hx y hy hxy
      refine ⟨hxy, ?_⟩
      rcases (Finset.mem_filter.mp hx).2 with hx' | hx' <;>
        rcases (Finset.mem_filter.mp hy).2 with hy' | hy'
      · exact Or.inl (hx'.trans hy'.symm)
      · exact Or.inr (Or.inl (hx'.trans hy'.symm))
      · exact Or.inr (Or.inr (Or.inl (hx'.trans hy'.symm)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (hx'.trans hy'.symm))))
    have hK₂_clq : ∀ x ∈ K₂, ∀ y ∈ K₂, x ≠ y → PlainAtom.adj x y := by
      intro x hx y hy hxy
      refine ⟨hxy, ?_⟩
      rcases (Finset.mem_filter.mp hx).2 with hx' | hx' <;>
        rcases (Finset.mem_filter.mp hy).2 with hy' | hy'
      · exact Or.inl (hx'.trans hy'.symm)
      · exact Or.inr (Or.inl (hx'.trans hy'.symm))
      · exact Or.inr (Or.inr (Or.inl (hx'.trans hy'.symm)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (hx'.trans hy'.symm))))
    have hK₃_clq : ∀ x ∈ K₃, ∀ y ∈ K₃, x ≠ y → PlainAtom.adj x y := by
      intro x hx y hy hxy
      refine ⟨hxy, ?_⟩
      rcases (Finset.mem_filter.mp hx).2 with hx' | hx' <;>
        rcases (Finset.mem_filter.mp hy).2 with hy' | hy'
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hx'.trans hy'.symm)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hx'.trans hy'.symm))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hx'.trans hy'.symm)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hx'.trans hy'.symm)))))))
    have hK₄_clq : ∀ x ∈ K₄, ∀ y ∈ K₄, x ≠ y → PlainAtom.adj x y := by
      intro x hx y hy hxy
      refine ⟨hxy, ?_⟩
      rcases (Finset.mem_filter.mp hx).2 with hx' | hx' <;>
        rcases (Finset.mem_filter.mp hy).2 with hy' | hy'
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hx'.trans hy'.symm)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hx'.trans hy'.symm))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hx'.trans hy'.symm)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hx'.trans hy'.symm)))))))
    have hZ : indepPoly PlainAtom.adj w (closedNhd PlainAtom.adj E) ≤
        (1 + K₁.sum w) * (1 + K₂.sum w) * (1 + K₃.sum w) * (1 + K₄.sum w) :=
      hCE.2 (PlainAtom hk G H palette) PlainAtom.adj w (closedNhd PlainAtom.adj E)
        K₁ K₂ K₃ K₄ hw_nonneg hcov hK₁_clq hK₂_clq hK₃_clq hK₄_clq
    have h1 : K₁.sum w ≤ 1 / 3 := hclique_sum_le K₁ (card_rowClique_le hdeg hpal_inj E.u)
    have h2 : K₂.sum w ≤ 1 / 3 := hclique_sum_le K₂ (card_rowClique_le hdeg hpal_inj E.v)
    have h3 : K₃.sum w ≤ 1 / 3 := hclique_sum_le K₃ (card_slotClique_le hdeg hpal_inj E.slot₁)
    have h4 : K₄.sum w ≤ 1 / 3 := hclique_sum_le K₄ (card_slotClique_le hdeg hpal_inj E.slot₂)
    have h0_1 : (0 : ℚ) ≤ K₁.sum w := Finset.sum_nonneg (fun x _ => hw_nonneg x)
    have h0_2 : (0 : ℚ) ≤ K₂.sum w := Finset.sum_nonneg (fun x _ => hw_nonneg x)
    have h0_3 : (0 : ℚ) ≤ K₃.sum w := Finset.sum_nonneg (fun x _ => hw_nonneg x)
    have h0_4 : (0 : ℚ) ≤ K₄.sum w := Finset.sum_nonneg (fun x _ => hw_nonneg x)
    have hprod : (1 + K₁.sum w) * (1 + K₂.sum w) * (1 + K₃.sum w) * (1 + K₄.sum w) ≤ 256 / 81 := by
      have ha : (1 + K₁.sum w) * (1 + K₂.sum w) ≤ (4 / 3) * (4 / 3) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
      have hb : (1 + K₃.sum w) * (1 + K₄.sum w) ≤ (4 / 3) * (4 / 3) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
      have hab : ((1 + K₁.sum w) * (1 + K₂.sum w)) * ((1 + K₃.sum w) * (1 + K₄.sum w)) ≤
          ((4 / 3) * (4 / 3)) * ((4 / 3) * (4 / 3)) :=
        mul_le_mul ha hb (mul_nonneg (by linarith) (by linarith)) (by norm_num)
      linarith
    have hZle : indepPoly PlainAtom.adj w (closedNhd PlainAtom.adj E) ≤ 256 / 81 :=
      hZ.trans hprod
    calc
      p E * indepPoly PlainAtom.adj w (closedNhd PlainAtom.adj E)
        ≤ p E * (256 / 81) := mul_le_mul_of_nonneg_left hZle (hp_nonneg E)
      _ = w E := by dsimp [w]; ring
  have hΩ_ne : (Finset.univ : Finset (Fin (cap n k) → Equiv.Perm (Fin k))).Nonempty :=
    ⟨fun _ => 1, Finset.mem_univ _⟩
  obtain ⟨ω, _, hω_avoid⟩ :=
    hCE.1 (Fin (cap n k) → Equiv.Perm (Fin k)) (PlainAtom hk G H palette)
      Finset.univ PlainAtom.adj PlainAtom.ev p w hΩ_ne
      PlainAtom.adj_irrefl PlainAtom.adj_symm hp_nonneg hw_pos
      (fun E D hdisj => plain_cond_bound hk2 E D hdisj) hCE_cond
  -- Step 6: construct the strongly equitable coloring `f` from `ω`
  let f : Fin n → ℕ := fun v => palette (ω (blockPos hk v).1 (blockPos hk v).2)
  have hf_col : H.IsColoring f := by
    refine ⟨fun v => ?_, fun u v huv hbad => ?_⟩
    · rw [hlist_eq v]
      exact hpal_mem _
    · have hne : u ≠ v := G.ne_of_adj huv
      have hbad_lt : ∀ a b : Fin n, a < b → G.Adj a b → ¬ H.bad a b (f a) (f b) := by
        intro a b hab hadj hbad'
        let ca := ω (blockPos hk a).1 (blockPos hk a).2
        let cb := ω (blockPos hk b).1 (blockPos hk b).2
        have hcompat : (blockPos hk a).1 = (blockPos hk b).1 → ca ≠ cb := by
          intro hblk hceq
          have h2 : (blockPos hk a).2 = (blockPos hk b).2 := by
            have : ω (blockPos hk a).1 (blockPos hk a).2 =
                ω (blockPos hk a).1 (blockPos hk b).2 := by
              simpa [ca, cb, hblk] using hceq
            exact (ω (blockPos hk a).1).injective this
          exact (ne_of_lt hab) (blockPos_injective hk (Prod.ext hblk h2))
        let E : PlainAtom hk G H palette := ⟨a, b, ca, cb, hab, hadj, hbad', hcompat⟩
        exact hω_avoid E ⟨rfl, rfl⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hbad_lt u v hlt huv hbad
      · exact hbad_lt v u hgt huv.symm (H.bad_symm hbad)
  -- Block injectivity of `colorClass f d` into `Fin (cap n k)`
  have hcls_inj : ∀ d : ℕ,
      Set.InjOn (fun v : Fin n => (blockPos hk v).1) (KCover.colorClass f d : Set (Fin n)) := by
    intro d u hu v hv hblk
    dsimp only at hblk
    have hfu : f u = d := (Finset.mem_filter.mp hu).2
    have hfv : f v = d := (Finset.mem_filter.mp hv).2
    have hc : ω (blockPos hk u).1 (blockPos hk u).2 = ω (blockPos hk v).1 (blockPos hk v).2 :=
      hpal_inj (hfu.trans hfv.symm)
    rw [hblk] at hc
    have h2 : (blockPos hk u).2 = (blockPos hk v).2 := (ω (blockPos hk v).1).injective hc
    exact blockPos_injective hk (Prod.ext hblk h2)
  have hf_eq : H.IsEquitableColoring f := by
    refine ⟨hf_col, fun d => ?_⟩
    rw [Fintype.card_fin]
    have hle : (KCover.colorClass f d).card ≤ (Finset.univ : Finset (Fin (cap n k))).card :=
      Finset.card_le_card_of_injOn (fun v => (blockPos hk v).1)
        (fun _ _ => Finset.mem_univ _) (hcls_inj d)
    simpa using hle
  -- Strong equity: every full color must appear in the last block `m - 1`, which has only `rem n k` real vertices
  have hm_pos : 0 < cap n k := cap_pos hn hk
  let jlast : Fin (cap n k) := ⟨cap n k - 1, Nat.sub_lt hm_pos Nat.one_pos⟩
  let rIdx : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => i.val < rem n k)
  have hrIdx_card : rIdx.card ≤ rem n k := by
    have hle : rIdx.card ≤ (Finset.range (rem n k)).card :=
      Finset.card_le_card_of_injOn (fun i : Fin k => i.val)
        (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h => Fin.ext h)
    simpa using hle
  have hfull_sub : KCover.fullColors k f ⊆ rIdx.image (fun i => palette (ω jlast i)) := by
    intro d hd
    have hcard : (KCover.colorClass f d).card = cap n k := by
      simpa [Fintype.card_fin] using (Finset.mem_filter.mp hd).2
    have himg_card : ((KCover.colorClass f d).image (fun v => (blockPos hk v).1)).card =
        (Finset.univ : Finset (Fin (cap n k))).card := by
      rw [Finset.card_image_of_injOn (hcls_inj d), hcard, Finset.card_univ, Fintype.card_fin]
    have himg_eq : (KCover.colorClass f d).image (fun v => (blockPos hk v).1) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using himg_card)
    have hj_mem : jlast ∈ (KCover.colorClass f d).image (fun v => (blockPos hk v).1) := by
      rw [himg_eq]; exact Finset.mem_univ jlast
    rcases Finset.mem_image.mp hj_mem with ⟨v, hv_cls, hv_blk⟩
    have hfv : f v = d := (Finset.mem_filter.mp hv_cls).2
    refine Finset.mem_image.mpr ⟨(blockPos hk v).2, ?_, ?_⟩
    · simp only [rIdx, Finset.mem_filter, Finset.mem_univ, true_and]
      have hdiv : v.val / k = cap n k - 1 := congrArg Fin.val hv_blk
      have hdm : k * (v.val / k) + v.val % k = v.val := Nat.div_add_mod v.val k
      have hrem : (cap n k - 1) * k + rem n k = n := mul_cap_add_rem hn hk
      have hvlt : v.val < n := v.isLt
      change v.val % k < rem n k
      rw [hdiv, Nat.mul_comm] at hdm
      omega
    · rw [← hv_blk]
      exact hfv
  refine ⟨f, hf_eq, ?_⟩
  rw [Fintype.card_fin]
  exact (Finset.card_le_card hfull_sub).trans (Finset.card_image_le.trans hrIdx_card)

end Core

end LinearDP.PlainAndDegOne.PlainCover
