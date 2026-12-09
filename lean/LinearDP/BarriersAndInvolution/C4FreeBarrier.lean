module

public import LinearDP.BarriersAndInvolution.ExteriorObstruction
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# `C₄`-Free Regular Graph Exterior-Extension Barrier (Theorem 3(a1))

Using two-term inclusion–exclusion on internal neighborhoods of `b` vertices with
small exterior degree, every `C₄`-free `Δ`-regular graph satisfies
`HasExteriorObstruction G k` whenever `1 ≤ b ≤ k` and
`k < b (Δ - b + 1) - \binom{b}{2}`.
-/

namespace LinearDP.BarriersAndInvolution

open LinearDP.SpecGate

/-- Two-term inclusion–exclusion upper bound when pairwise intersections have size `≤ 1`:
`∑_{u ∈ B} |F u| ≤ |⋃_{u ∈ B} F u| + \binom{|B|}{2}`. -/
lemma sum_card_le_card_biUnion_add_choose_two {α β : Type*} [DecidableEq α] [DecidableEq β]
    (B : Finset α) (F : α → Finset β)
    (hinter : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → (F u ∩ F v).card ≤ 1) :
    B.sum (fun u => (F u).card) ≤ (B.biUnion F).card + B.card.choose 2 := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hinter_s : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → (F u ∩ F v).card ≤ 1 :=
      fun u hu v hv hne =>
        hinter u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv) hne
    have hih := ih hinter_s
    have hcap : (F x ∩ s.biUnion F).card ≤ s.card := by
      have hEq : F x ∩ s.biUnion F = s.biUnion (fun u => F x ∩ F u) := by
        ext y
        simp only [Finset.mem_inter, Finset.mem_biUnion]
        constructor
        · rintro ⟨hyx, u, hu, hyu⟩
          exact ⟨u, hu, hyx, hyu⟩
        · rintro ⟨u, hu, hyx, hyu⟩
          exact ⟨hyx, u, hu, hyu⟩
      rw [hEq]
      calc (s.biUnion (fun u => F x ∩ F u)).card
          ≤ s.sum (fun u => (F x ∩ F u).card) := Finset.card_biUnion_le
        _ ≤ s.sum (fun _ => 1) := by
            refine Finset.sum_le_sum (fun u hu => ?_)
            have hxu : x ≠ u := fun h => hx (h ▸ hu)
            exact hinter x (Finset.mem_insert_self x s) u (Finset.mem_insert_of_mem hu) hxu
        _ = s.card := by simp
    have hunion : (F x ∪ s.biUnion F).card + (F x ∩ s.biUnion F).card =
        (F x).card + (s.biUnion F).card :=
      Finset.card_union_add_card_inter (F x) (s.biUnion F)
    have hchoose : (s.card + 1).choose 2 = s.card.choose 2 + s.card := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
    rw [Finset.sum_insert hx, Finset.biUnion_insert, Finset.card_insert_of_notMem hx, hchoose]
    omega

/-- **Theorem 3(a1)**: `C₄`-free `Δ`-regular exterior-extension barrier. -/
theorem c4free_exterior_obstruction
    (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (Δ k b : ℕ)
    (hC4 : IsC4Free G)
    (hreg : G.IsRegularOfDegree Δ)
    (_h2k : 2 * k ≤ n)
    (hb1 : 1 ≤ b) (hbk : b ≤ k)
    (hineq : (k : ℤ) < (b : ℤ) * ((Δ : ℤ) - (b : ℤ) + 1) - ((b.choose 2 : ℕ) : ℤ)) :
    HasExteriorObstruction G k := by
  have hk1 : 1 ≤ k := le_trans hb1 hbk
  have hb_le_Δ : b ≤ Δ := by
    by_contra hgt
    have hle0 : (Δ : ℤ) - (b : ℤ) + 1 ≤ 0 := by omega
    have hb_nonneg : (0 : ℤ) ≤ (b : ℤ) := by omega
    have hprod : (b : ℤ) * ((Δ : ℤ) - (b : ℤ) + 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hb_nonneg hle0
    have hch : (0 : ℤ) ≤ ((b.choose 2 : ℕ) : ℤ) := by omega
    omega
  refine hasExteriorObstruction_of_forall_low_extDeg G hk1 ?_
  intro X hX hall
  have hLb : b ≤ (X.filter (fun x => extDeg G X x < b)).card := hall b hb1 hbk
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hLb
  let F : Fin n → Finset (Fin n) := fun u => G.neighborFinset u ∩ X
  have huniq := (isC4Free_iff_common_neighbor_unique G).mp hC4
  have hinter : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → (F u ∩ F v).card ≤ 1 := by
    intro u _ v _ huv
    refine Finset.card_le_one.mpr ?_
    intro x hx y hy
    simp only [F, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hx hy
    exact huniq u v huv x y hx.1.1 hx.2.1 hy.1.1 hy.2.1
  have hIE := sum_card_le_card_biUnion_add_choose_two B F hinter
  have hbi_sub : B.biUnion F ⊆ X := by
    intro w hw
    rcases Finset.mem_biUnion.mp hw with ⟨u, _, hwu⟩
    exact (Finset.mem_inter.mp hwu).2
  have hbi_card : (B.biUnion F).card ≤ k := by
    rw [← hX]
    exact Finset.card_le_card hbi_sub
  have hdeg_in : ∀ u ∈ B, Δ - b + 1 ≤ (F u).card := by
    intro u hu
    have hu_filt := hBsub hu
    have hext_lt : extDeg G X u < b := (Finset.mem_filter.mp hu_filt).2
    have hsplit : (F u).card + extDeg G X u = (G.neighborFinset u).card := by
      simp [F, extDeg, extNeighbors]
    have hdeg_u : (G.neighborFinset u).card = Δ := by
      simpa [SimpleGraph.card_neighborFinset_eq_degree] using hreg u
    omega
  have hsum_ge : b * (Δ - b + 1) ≤ B.sum (fun u => (F u).card) := by
    calc b * (Δ - b + 1) = B.sum (fun _ => Δ - b + 1) := by
            rw [Finset.sum_const, hBcard, smul_eq_mul]
      _ ≤ B.sum (fun u => (F u).card) := Finset.sum_le_sum hdeg_in
  have hnat : b * (Δ - b + 1) ≤ k + b.choose 2 := by
    rw [hBcard] at hIE
    omega
  have hint : ((b * (Δ - b + 1) : ℕ) : ℤ) ≤ ((k + b.choose 2 : ℕ) : ℤ) := by
    exact_mod_cast hnat
  have hsub_cast : ((Δ - b : ℕ) : ℤ) = (Δ : ℤ) - (b : ℤ) := by omega
  push_cast at hint
  rw [hsub_cast] at hint
  linarith

end LinearDP.BarriersAndInvolution
