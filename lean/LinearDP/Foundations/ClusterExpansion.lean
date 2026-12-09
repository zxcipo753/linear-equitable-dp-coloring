module

public import LinearDP.Contracts

@[expose] public section

/-!
# Conditional Cluster Expansion and Four-Clique Bound (Lemma 2 & Section 5)

Proves `LinearDP.Contracts.ClusterExpansionContract` completely over `ℚ`:
1. Harvey–Vondrák induction for the Bissacot–Fernández–Procacci–Scoppola
   conditional cluster-expansion criterion (Lemma 2).
2. Four-clique cover upper bound on the independence polynomial `Z(W)`.
-/

namespace LinearDP.Foundations

open LinearDP.Contracts

section IndepPolyHelpers

variable {I : Type} [DecidableEq I]

/-- The finite family of independent subsets of `S` under `adj`. -/
def indepSets (adj : I → I → Prop) [DecidableRel adj] (S : Finset I) : Finset (Finset I) :=
  S.powerset.filter (fun J => ∀ x ∈ J, ∀ y ∈ J, x ≠ y → ¬ adj x y)

lemma indepPoly_eq_sum_indepSets (adj : I → I → Prop) [DecidableRel adj]
    (w : I → ℚ) (S : Finset I) :
    indepPoly adj w S = (indepSets adj S).sum (fun J => J.prod w) :=
  rfl

lemma mem_indepSets {adj : I → I → Prop} [DecidableRel adj] {S J : Finset I} :
    J ∈ indepSets adj S ↔ J ⊆ S ∧ ∀ x ∈ J, ∀ y ∈ J, x ≠ y → ¬ adj x y := by
  simp [indepSets]

lemma empty_mem_indepSets (adj : I → I → Prop) [DecidableRel adj] (S : Finset I) :
    ∅ ∈ indepSets adj S := by
  simp [indepSets]

lemma indepSets_mono {adj : I → I → Prop} [DecidableRel adj] {S T : Finset I} (hST : S ⊆ T) :
    indepSets adj S ⊆ indepSets adj T := by
  intro J hJ
  rw [mem_indepSets] at hJ ⊢
  exact ⟨hJ.1.trans hST, hJ.2⟩

lemma prod_nonneg_of_nonneg {w : I → ℚ} (hw : ∀ i, 0 ≤ w i) (J : Finset I) :
    0 ≤ J.prod w := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_nonneg (hw a) ih

lemma one_le_indepPoly {adj : I → I → Prop} [DecidableRel adj] {w : I → ℚ}
    (hw : ∀ i, 0 ≤ w i) (S : Finset I) :
    1 ≤ indepPoly adj w S := by
  rw [indepPoly_eq_sum_indepSets]
  have h1 : (1 : ℚ) = (∅ : Finset I).prod w := by simp
  rw [h1]
  exact Finset.single_le_sum (fun J _ => prod_nonneg_of_nonneg hw J) (empty_mem_indepSets adj S)

lemma indepPoly_pos {adj : I → I → Prop} [DecidableRel adj] {w : I → ℚ}
    (hw : ∀ i, 0 ≤ w i) (S : Finset I) :
    0 < indepPoly adj w S :=
  lt_of_lt_of_le (by norm_num) (one_le_indepPoly hw S)

lemma indepPoly_nonneg {adj : I → I → Prop} [DecidableRel adj] {w : I → ℚ}
    (hw : ∀ i, 0 ≤ w i) (S : Finset I) :
    0 ≤ indepPoly adj w S :=
  le_of_lt (indepPoly_pos hw S)

lemma indepPoly_mono {adj : I → I → Prop} [DecidableRel adj] {w : I → ℚ}
    (hw : ∀ i, 0 ≤ w i) {S T : Finset I} (hST : S ⊆ T) :
    indepPoly adj w S ≤ indepPoly adj w T := by
  rw [indepPoly_eq_sum_indepSets, indepPoly_eq_sum_indepSets]
  exact Finset.sum_le_sum_of_subset_of_nonneg (indepSets_mono hST)
    (fun J _ _ => prod_nonneg_of_nonneg hw J)

lemma indepPoly_union_le_of_disjoint {adj : I → I → Prop} [DecidableRel adj] {w : I → ℚ}
    (hw : ∀ i, 0 ≤ w i) {A B : Finset I} (hAB : Disjoint A B) :
    indepPoly adj w (A ∪ B) ≤ indepPoly adj w A * indepPoly adj w B := by
  rw [indepPoly_eq_sum_indepSets, indepPoly_eq_sum_indepSets, indepPoly_eq_sum_indepSets]
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  let φ : Finset I → Finset I × Finset I := fun J => (J ∩ A, J ∩ B)
  have hφ_mem : ∀ J ∈ indepSets adj (A ∪ B), φ J ∈ indepSets adj A ×ˢ indepSets adj B := by
    intro J hJ
    rcases mem_indepSets.mp hJ with ⟨_, hind⟩
    rw [Finset.mem_product, mem_indepSets, mem_indepSets]
    refine ⟨⟨Finset.inter_subset_right, ?_⟩, ⟨Finset.inter_subset_right, ?_⟩⟩
    · intro x hx y hy hne
      exact hind x (Finset.mem_of_mem_inter_left hx) y (Finset.mem_of_mem_inter_left hy) hne
    · intro x hx y hy hne
      exact hind x (Finset.mem_of_mem_inter_left hx) y (Finset.mem_of_mem_inter_left hy) hne
  have hφ_inj : Set.InjOn φ (indepSets adj (A ∪ B) : Set (Finset I)) := by
    intro J₁ hJ₁ J₂ hJ₂ heq
    have h1 : J₁ ⊆ A ∪ B := (mem_indepSets.mp hJ₁).1
    have h2 : J₂ ⊆ A ∪ B := (mem_indepSets.mp hJ₂).1
    have hA : J₁ ∩ A = J₂ ∩ A := congrArg Prod.fst heq
    have hB : J₁ ∩ B = J₂ ∩ B := congrArg Prod.snd heq
    have hJ₁_eq : J₁ = (J₁ ∩ A) ∪ (J₁ ∩ B) := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr h1]
    have hJ₂_eq : J₂ = (J₂ ∩ A) ∪ (J₂ ∩ B) := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr h2]
    rw [hJ₁_eq, hJ₂_eq, hA, hB]
  have hprod_eq : ∀ J ∈ indepSets adj (A ∪ B),
      J.prod w = (φ J).1.prod w * (φ J).2.prod w := by
    intro J hJ
    have hsub : J ⊆ A ∪ B := (mem_indepSets.mp hJ).1
    have hsplit : J = (J ∩ A) ∪ (J ∩ B) := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsub]
    have hdisjJ : Disjoint (J ∩ A) (J ∩ B) :=
      hAB.mono Finset.inter_subset_right Finset.inter_subset_right
    conv_lhs => rw [hsplit]
    exact Finset.prod_union hdisjJ
  calc
    (indepSets adj (A ∪ B)).sum (fun J => J.prod w)
      = (indepSets adj (A ∪ B)).sum (fun J => (φ J).1.prod w * (φ J).2.prod w) :=
        Finset.sum_congr rfl hprod_eq
    _ = ((indepSets adj (A ∪ B)).image φ).sum (fun p => p.1.prod w * p.2.prod w) :=
        (Finset.sum_image (f := fun p : Finset I × Finset I => p.1.prod w * p.2.prod w)
          (fun _ h₁ _ h₂ h => hφ_inj h₁ h₂ h)).symm
    _ ≤ (indepSets adj A ×ˢ indepSets adj B).sum (fun p => p.1.prod w * p.2.prod w) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          rcases Finset.mem_image.mp hp with ⟨J, hJ, rfl⟩
          exact hφ_mem J hJ
        · intro p _ _
          exact mul_nonneg (prod_nonneg_of_nonneg hw p.1) (prod_nonneg_of_nonneg hw p.2)

lemma indepPoly_union_le {adj : I → I → Prop} [DecidableRel adj] {w : I → ℚ}
    (hw : ∀ i, 0 ≤ w i) (A B : Finset I) :
    indepPoly adj w (A ∪ B) ≤ indepPoly adj w A * indepPoly adj w B := by
  have hunion : A ∪ B = A ∪ (B \ A) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  rw [hunion]
  refine (indepPoly_union_le_of_disjoint hw Finset.disjoint_sdiff).trans ?_
  exact mul_le_mul_of_nonneg_left (indepPoly_mono hw Finset.sdiff_subset) (indepPoly_nonneg hw A)

lemma indepPoly_clique_le {adj : I → I → Prop} [DecidableRel adj] {w : I → ℚ}
    (hw : ∀ i, 0 ≤ w i) {K : Finset I}
    (hK : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → adj x y) :
    indepPoly adj w K ≤ 1 + K.sum w := by
  rw [indepPoly_eq_sum_indepSets]
  let S₀ : Finset (Finset I) := insert ∅ (K.image (fun x => ({x} : Finset I)))
  have hsub : indepSets adj K ⊆ S₀ := by
    intro J hJ
    rcases mem_indepSets.mp hJ with ⟨hJK, hind⟩
    dsimp only [S₀]
    rw [Finset.mem_insert, Finset.mem_image]
    rcases J.eq_empty_or_nonempty with rfl | ⟨x, hxJ⟩
    · exact Or.inl rfl
    · right
      refine ⟨x, hJK hxJ, ?_⟩
      ext y
      rw [Finset.mem_singleton]
      constructor
      · rintro rfl
        exact hxJ
      · intro hyJ
        by_contra hne
        exact hind y hyJ x hxJ hne (hK y (hJK hyJ) x (hJK hxJ) hne)
  have hnot_empty : (∅ : Finset I) ∉ K.image (fun x => ({x} : Finset I)) := by
    simp
  have hsumS₀ : S₀.sum (fun J => J.prod w) = 1 + K.sum w := by
    dsimp only [S₀]
    rw [Finset.sum_insert hnot_empty, Finset.prod_empty]
    congr 1
    rw [Finset.sum_image]
    · exact Finset.sum_congr rfl (fun x _ => by simp)
    · intro x _ y _ h
      exact Finset.singleton_injective h
  rw [← hsumS₀]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun J _ _ => prod_nonneg_of_nonneg hw J)

lemma indepPoly_four_cliques {adj : I → I → Prop} [DecidableRel adj] {w : I → ℚ}
    (hw : ∀ i, 0 ≤ w i) {W K₁ K₂ K₃ K₄ : Finset I}
    (hW : W ⊆ K₁ ∪ K₂ ∪ K₃ ∪ K₄)
    (hK₁ : ∀ x ∈ K₁, ∀ y ∈ K₁, x ≠ y → adj x y)
    (hK₂ : ∀ x ∈ K₂, ∀ y ∈ K₂, x ≠ y → adj x y)
    (hK₃ : ∀ x ∈ K₃, ∀ y ∈ K₃, x ≠ y → adj x y)
    (hK₄ : ∀ x ∈ K₄, ∀ y ∈ K₄, x ≠ y → adj x y) :
    indepPoly adj w W ≤
      (1 + K₁.sum w) * (1 + K₂.sum w) * (1 + K₃.sum w) * (1 + K₄.sum w) := by
  have h1 : indepPoly adj w K₁ ≤ 1 + K₁.sum w := indepPoly_clique_le hw hK₁
  have h2 : indepPoly adj w K₂ ≤ 1 + K₂.sum w := indepPoly_clique_le hw hK₂
  have h3 : indepPoly adj w K₃ ≤ 1 + K₃.sum w := indepPoly_clique_le hw hK₃
  have h4 : indepPoly adj w K₄ ≤ 1 + K₄.sum w := indepPoly_clique_le hw hK₄
  have hp1 : 0 ≤ indepPoly adj w K₁ := indepPoly_nonneg hw K₁
  have hp2 : 0 ≤ indepPoly adj w K₂ := indepPoly_nonneg hw K₂
  have hp3 : 0 ≤ indepPoly adj w K₃ := indepPoly_nonneg hw K₃
  have hp4 : 0 ≤ indepPoly adj w K₄ := indepPoly_nonneg hw K₄
  have hb1 : 0 ≤ 1 + K₁.sum w := le_trans hp1 h1
  have hb2 : 0 ≤ 1 + K₂.sum w := le_trans hp2 h2
  have hb3 : 0 ≤ 1 + K₃.sum w := le_trans hp3 h3
  calc
    indepPoly adj w W
      ≤ indepPoly adj w (K₁ ∪ K₂ ∪ K₃ ∪ K₄) := indepPoly_mono hw hW
    _ ≤ indepPoly adj w (K₁ ∪ K₂ ∪ K₃) * indepPoly adj w K₄ := indepPoly_union_le hw _ _
    _ ≤ (indepPoly adj w (K₁ ∪ K₂) * indepPoly adj w K₃) * indepPoly adj w K₄ :=
        mul_le_mul_of_nonneg_right (indepPoly_union_le hw _ _) hp4
    _ ≤ ((indepPoly adj w K₁ * indepPoly adj w K₂) * indepPoly adj w K₃) * indepPoly adj w K₄ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (indepPoly_union_le hw _ _) hp3) hp4
    _ ≤ ((1 + K₁.sum w) * (1 + K₂.sum w) * (1 + K₃.sum w)) * (1 + K₄.sum w) := by
        have h12 : indepPoly adj w K₁ * indepPoly adj w K₂ ≤ (1 + K₁.sum w) * (1 + K₂.sum w) :=
          mul_le_mul h1 h2 hp2 hb1
        have h123 : indepPoly adj w K₁ * indepPoly adj w K₂ * indepPoly adj w K₃ ≤
            (1 + K₁.sum w) * (1 + K₂.sum w) * (1 + K₃.sum w) :=
          mul_le_mul h12 h3 hp3 (mul_nonneg hb1 hb2)
        exact mul_le_mul h123 h4 hp4 (mul_nonneg (mul_nonneg hb1 hb2) hb3)

end IndepPolyHelpers

section ClusterExpansion

variable {Ω I : Type} [DecidableEq Ω] [Fintype I] [DecidableEq I]

lemma mem_closedNhd_iff {adj : I → I → Prop} [DecidableRel adj] {i j : I} :
    j ∈ closedNhd adj i ↔ j = i ∨ adj i j := by
  simp [closedNhd]

lemma self_mem_closedNhd (adj : I → I → Prop) [DecidableRel adj] (i : I) :
    i ∈ closedNhd adj i := by
  simp [closedNhd]

lemma indepPoly_insert_eq {adj : I → I → Prop} [DecidableRel adj]
    (hsym : ∀ i j, adj i j → adj j i) (w : I → ℚ) {C : Finset I} {i : I} (hi : i ∉ C) :
    indepPoly adj w (insert i C) =
      indepPoly adj w C + w i * indepPoly adj w (C \ closedNhd adj i) := by
  rw [indepPoly_eq_sum_indepSets, indepPoly_eq_sum_indepSets, indepPoly_eq_sum_indepSets]
  rw [← Finset.sum_filter_add_sum_filter_not (indepSets adj (insert i C)) (fun J => i ∉ J)]
  congr 1
  · congr 1
    ext J
    simp only [Finset.mem_filter, mem_indepSets]
    constructor
    · rintro ⟨⟨hsub, hind⟩, hni⟩
      refine ⟨?_, hind⟩
      intro x hx
      rcases Finset.mem_insert.mp (hsub hx) with rfl | hxC
      · exact (hni hx).elim
      · exact hxC
    · rintro ⟨hsub, hind⟩
      refine ⟨⟨hsub.trans (Finset.subset_insert i C), hind⟩, fun hiJ => hi (hsub hiJ)⟩
  · have hfilter_eq : (indepSets adj (insert i C)).filter (fun J => ¬ i ∉ J) =
        (indepSets adj (C \ closedNhd adj i)).image (insert i) := by
      ext J
      simp only [Finset.mem_filter, not_not, mem_indepSets, Finset.mem_image]
      constructor
      · rintro ⟨⟨hsub, hind⟩, hiJ⟩
        refine ⟨J.erase i, ⟨?_, ?_⟩, Finset.insert_erase hiJ⟩
        · intro x hx
          rcases Finset.mem_erase.mp hx with ⟨hxi, hxJ⟩
          rw [Finset.mem_sdiff, mem_closedNhd_iff]
          refine ⟨?_, ?_⟩
          · rcases Finset.mem_insert.mp (hsub hxJ) with rfl | hxC
            · exact (hxi rfl).elim
            · exact hxC
          · rintro (rfl | hadj)
            · exact hxi rfl
            · exact hind i hiJ x hxJ (Ne.symm hxi) hadj
        · intro x hx y hy hne
          exact hind x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hne
      · rintro ⟨J', ⟨hsub', hind'⟩, rfl⟩
        refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self i J'⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with hxi | hxJ'
          · rw [hxi]
            exact Finset.mem_insert_self i C
          · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mp (hsub' hxJ')).1
        · intro x hx y hy hne
          rcases Finset.mem_insert.mp hx with hxi | hxJ' <;>
          rcases Finset.mem_insert.mp hy with hyi | hyJ'
          · exact (hne (hxi.trans hyi.symm)).elim
          · rw [hxi]
            intro hadj
            exact (Finset.mem_sdiff.mp (hsub' hyJ')).2 (mem_closedNhd_iff.mpr (Or.inr hadj))
          · rw [hyi]
            intro hadj
            exact (Finset.mem_sdiff.mp (hsub' hxJ')).2
              (mem_closedNhd_iff.mpr (Or.inr (hsym x i hadj)))
          · exact hind' x hxJ' y hyJ' hne
    rw [hfilter_eq, Finset.sum_image, Finset.mul_sum]
    · apply Finset.sum_congr rfl
      intro J' hJ'
      have hni' : i ∉ J' := by
        intro hiJ'
        exact (Finset.mem_sdiff.mp ((mem_indepSets.mp hJ').1 hiJ')).2 (self_mem_closedNhd adj i)
      exact Finset.prod_insert hni'
    · intro J₁ hJ₁ J₂ hJ₂ heq
      have hni₁ : i ∉ J₁ := fun hiJ₁ =>
        (Finset.mem_sdiff.mp ((mem_indepSets.mp hJ₁).1 hiJ₁)).2 (self_mem_closedNhd adj i)
      have hni₂ : i ∉ J₂ := fun hiJ₂ =>
        (Finset.mem_sdiff.mp ((mem_indepSets.mp hJ₂).1 hiJ₂)).2 (self_mem_closedNhd adj i)
      have := congrArg (fun S => S.erase i) heq
      simpa [Finset.erase_insert hni₁, Finset.erase_insert hni₂] using this

/-- Key cluster-expansion inequality on `Z = indepPoly adj w`. -/
lemma indepPoly_step_bound {adj : I → I → Prop} [DecidableRel adj]
    (hsym : ∀ i j, adj i j → adj j i) {p w : I → ℚ}
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ i, 0 ≤ w i)
    (hce : ∀ i, p i * indepPoly adj w (closedNhd adj i) ≤ w i)
    {C : Finset I} {i : I} (hi : i ∉ C) :
    indepPoly adj w C + p i * indepPoly adj w (C ∪ closedNhd adj i) ≤
      indepPoly adj w (insert i C) := by
  rw [indepPoly_insert_eq hsym w hi]
  have hunion : C ∪ closedNhd adj i = (C \ closedNhd adj i) ∪ closedNhd adj i := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hsubmult : indepPoly adj w (C ∪ closedNhd adj i) ≤
      indepPoly adj w (C \ closedNhd adj i) * indepPoly adj w (closedNhd adj i) := by
    rw [hunion]
    exact indepPoly_union_le_of_disjoint hw Finset.sdiff_disjoint
  have h1 : p i * indepPoly adj w (C ∪ closedNhd adj i) ≤
      p i * (indepPoly adj w (C \ closedNhd adj i) * indepPoly adj w (closedNhd adj i)) :=
    mul_le_mul_of_nonneg_left hsubmult (hp i)
  have h2 : p i * (indepPoly adj w (C \ closedNhd adj i) * indepPoly adj w (closedNhd adj i)) =
      (p i * indepPoly adj w (closedNhd adj i)) * indepPoly adj w (C \ closedNhd adj i) := by
    ring
  have h3 : (p i * indepPoly adj w (closedNhd adj i)) * indepPoly adj w (C \ closedNhd adj i) ≤
      w i * indepPoly adj w (C \ closedNhd adj i) :=
    mul_le_mul_of_nonneg_right (hce i) (indepPoly_nonneg hw _)
  linarith

/-- Harvey–Vondrák proof of Lemma 2 (Conditional Cluster Expansion over `ℚ`). -/
lemma conditional_cluster_expansion
    (Ω_set : Finset Ω) (adj : I → I → Prop) [DecidableRel adj]
    (ev : I → Ω → Prop) [∀ i, DecidablePred (ev i)]
    (p w : I → ℚ)
    (hΩ : Ω_set.Nonempty)
    (_hirr : ∀ i, ¬ adj i i)
    (hsym : ∀ i j, adj i j → adj j i)
    (hp : ∀ i, 0 ≤ p i)
    (hw : ∀ i, 0 < w i)
    (hcond : ∀ i : I, ∀ D : Finset I, Disjoint D (closedNhd adj i) →
      ((Ω_set.filter (fun ω => ev i ω ∧ ∀ j ∈ D, ¬ ev j ω)).card : ℚ) ≤
        p i * ((Ω_set.filter (fun ω => ∀ j ∈ D, ¬ ev j ω)).card : ℚ))
    (hce : ∀ i : I, p i * indepPoly adj w (closedNhd adj i) ≤ w i) :
    ∃ ω ∈ Ω_set, ∀ i : I, ¬ ev i ω := by
  have hw0 : ∀ i, 0 ≤ w i := fun i => le_of_lt (hw i)
  let Q : Finset I → ℚ := fun S =>
    ((Ω_set.filter (fun ω => ∀ j ∈ S, ¬ ev j ω)).card : ℚ)
  let comp : Finset I → Finset I := fun S => Finset.univ \ S
  let Z : Finset I → ℚ := indepPoly adj w
  have hZpos : ∀ T : Finset I, 0 < Z T := fun T => indepPoly_pos hw0 T
  have hcomp_erase : ∀ (S : Finset I) (i : I), i ∈ S →
      comp (S.erase i) = insert i (comp S) := by
    intro S i hiS
    ext x
    simp only [comp, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase,
      Finset.mem_insert]
    by_cases hxi : x = i
    · subst hxi
      simp [hiS]
    · simp [hxi]
  have hnot_mem_comp : ∀ (S : Finset I) (i : I), i ∈ S → i ∉ comp S := by
    intro S i hiS
    simp [comp, hiS]
  have hcomp_sdiff_nhd : ∀ (S : Finset I) (i : I),
      comp (S \ closedNhd adj i) = comp S ∪ closedNhd adj i := by
    intro S i
    ext x
    simp only [comp, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
    tauto
  -- Main induction on `n = S.card`
  have hind : ∀ (n : ℕ) (S : Finset I), S.card = n →
      0 < Q S ∧ ∀ i ∈ S, Q (S.erase i) * Z (comp S) ≤ Q S * Z (insert i (comp S)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hScard
      -- Telescoping helper: for any `D ⊆ U` with `U.card < n`, `Q D * Z (comp U) ≤ Q U * Z (comp D)`
      have htelescope : ∀ (U D : Finset I), D ⊆ U → U.card < n →
          Q D * Z (comp U) ≤ Q U * Z (comp D) := by
        intro U
        have hrec : ∀ (k : ℕ) (U D : Finset I), (U \ D).card = k → D ⊆ U → U.card < n →
            Q D * Z (comp U) ≤ Q U * Z (comp D) := by
          intro k
          induction k with
          | zero =>
            intro U D hk hDU _
            have heq : U \ D = ∅ := Finset.card_eq_zero.mp hk
            have hUD : U = D := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp heq) hDU
            subst hUD
            exact le_rfl
          | succ k ihk =>
            intro U D hk hDU hUcard
            have hne : (U \ D).Nonempty := Finset.card_pos.mp (by omega)
            rcases hne with ⟨j, hj⟩
            rcases Finset.mem_sdiff.mp hj with ⟨hjU, hjD⟩
            let U' : Finset I := U.erase j
            have hDU' : D ⊆ U' := Finset.subset_erase.mpr ⟨hDU, hjD⟩
            have hU'card : U'.card < n :=
              lt_trans (Finset.card_erase_lt_of_mem hjU) hUcard
            have hsdiff_eq : U' \ D = (U \ D).erase j := by
              ext x
              simp only [U', Finset.mem_sdiff, Finset.mem_erase]
              tauto
            have hk' : (U' \ D).card = k := by
              rw [hsdiff_eq, Finset.card_erase_of_mem hj, hk]
              omega
            have h1 : Q D * Z (comp U') ≤ Q U' * Z (comp D) := ihk U' D hk' hDU' hU'card
            have hstep : Q U' * Z (comp U) ≤ Q U * Z (insert j (comp U)) :=
              (ih U.card hUcard U rfl).2 j hjU
            rw [← hcomp_erase U j hjU] at hstep
            have hZU' : 0 < Z (comp U') := hZpos (comp U')
            have hZU : 0 < Z (comp U) := hZpos (comp U)
            have hZD : 0 < Z (comp D) := hZpos (comp D)
            have hmul1 : (Q D * Z (comp U')) * Z (comp U) ≤ (Q U' * Z (comp D)) * Z (comp U) :=
              mul_le_mul_of_nonneg_right h1 (le_of_lt hZU)
            have hmul2 : (Q U' * Z (comp U)) * Z (comp D) ≤ (Q U * Z (comp U')) * Z (comp D) :=
              mul_le_mul_of_nonneg_right hstep (le_of_lt hZD)
            have hcomb : (Q D * Z (comp U)) * Z (comp U') ≤ (Q U * Z (comp D)) * Z (comp U') := by
              linarith
            exact le_of_mul_le_mul_right hcomb hZU'
        intro D hDU hUcard
        exact hrec (U \ D).card U D rfl hDU hUcard
      -- Prove the ratio inequality for every `i ∈ S`
      have hratio : ∀ i ∈ S, Q (S.erase i) * Z (comp S) ≤ Q S * Z (insert i (comp S)) := by
        intro i hiS
        let U : Finset I := S.erase i
        let D : Finset I := S \ closedNhd adj i
        have hDU : D ⊆ U := by
          intro x hx
          rcases Finset.mem_sdiff.mp hx with ⟨hxS, hxnhd⟩
          have hxi : x ≠ i := fun h => hxnhd (h ▸ self_mem_closedNhd adj i)
          exact Finset.mem_erase.mpr ⟨hxi, hxS⟩
        have hUcard : U.card < n := by
          rw [← hScard]
          exact Finset.card_erase_lt_of_mem hiS
        have hQU_pos : 0 < Q U := (ih U.card hUcard U rfl).1
        -- `Q U ≤ Q S + p i * Q D`
        have hfilter_sub :
            Ω_set.filter (fun ω => ∀ j ∈ U, ¬ ev j ω) ⊆
              Ω_set.filter (fun ω => ∀ j ∈ S, ¬ ev j ω) ∪
              Ω_set.filter (fun ω => ev i ω ∧ ∀ j ∈ D, ¬ ev j ω) := by
          intro ω hω
          rcases Finset.mem_filter.mp hω with ⟨hωΩ, hωU⟩
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          by_cases hevi : ev i ω
          · right
            exact ⟨hωΩ, hevi, fun j hjD => hωU j (hDU hjD)⟩
          · left
            refine ⟨hωΩ, fun j hjS => ?_⟩
            by_cases hji : j = i
            · exact hji ▸ hevi
            · exact hωU j (Finset.mem_erase.mpr ⟨hji, hjS⟩)
        have hcard_le :
            (Ω_set.filter (fun ω => ∀ j ∈ U, ¬ ev j ω)).card ≤
              (Ω_set.filter (fun ω => ∀ j ∈ S, ¬ ev j ω)).card +
              (Ω_set.filter (fun ω => ev i ω ∧ ∀ j ∈ D, ¬ ev j ω)).card :=
          (Finset.card_le_card hfilter_sub).trans (Finset.card_union_le _ _)
        have hcard_q : Q U ≤ Q S + ((Ω_set.filter (fun ω => ev i ω ∧ ∀ j ∈ D, ¬ ev j ω)).card : ℚ) := by
          dsimp only [Q]
          exact_mod_cast hcard_le
        have hcond_i :
            ((Ω_set.filter (fun ω => ev i ω ∧ ∀ j ∈ D, ¬ ev j ω)).card : ℚ) ≤ p i * Q D :=
          hcond i D Finset.sdiff_disjoint
        have hQineq : Q U ≤ Q S + p i * Q D := le_trans hcard_q (by linarith)
        have htele : Q D * Z (comp U) ≤ Q U * Z (comp D) := htelescope U D hDU hUcard
        rw [hcomp_erase S i hiS, hcomp_sdiff_nhd S i] at htele
        have hZstep : Z (comp S) + p i * Z (comp S ∪ closedNhd adj i) ≤ Z (insert i (comp S)) :=
          indepPoly_step_bound hsym hp hw0 hce (hnot_mem_comp S i hiS)
        have hZins_pos : 0 < Z (insert i (comp S)) := hZpos (insert i (comp S))
        have h1 : Q U * Z (insert i (comp S)) ≤ (Q S + p i * Q D) * Z (insert i (comp S)) :=
          mul_le_mul_of_nonneg_right hQineq (le_of_lt hZins_pos)
        have h2 : p i * (Q D * Z (insert i (comp S))) ≤
            p i * (Q U * Z (comp S ∪ closedNhd adj i)) :=
          mul_le_mul_of_nonneg_left htele (hp i)
        have h3 : Q U * (Z (comp S) + p i * Z (comp S ∪ closedNhd adj i)) ≤
            Q U * Z (insert i (comp S)) :=
          mul_le_mul_of_nonneg_left hZstep (le_of_lt hQU_pos)
        linarith
      -- Prove `0 < Q S`
      have hQS_pos : 0 < Q S := by
        rcases S.eq_empty_or_nonempty with rfl | ⟨i, hiS⟩
        · dsimp only [Q]
          have hfilt : Ω_set.filter (fun ω => ∀ j ∈ (∅ : Finset I), ¬ ev j ω) = Ω_set := by
            simp
          rw [hfilt]
          exact_mod_cast hΩ.card_pos
        · have hUcard : (S.erase i).card < n := by
            rw [← hScard]
            exact Finset.card_erase_lt_of_mem hiS
          have hQU_pos : 0 < Q (S.erase i) := (ih (S.erase i).card hUcard (S.erase i) rfl).1
          have hZC_pos : 0 < Z (comp S) := hZpos (comp S)
          have hZins_pos : 0 < Z (insert i (comp S)) := hZpos (insert i (comp S))
          have hprod_pos : 0 < Q S * Z (insert i (comp S)) :=
            lt_of_lt_of_le (mul_pos hQU_pos hZC_pos) (hratio i hiS)
          exact pos_of_mul_pos_left hprod_pos (le_of_lt hZins_pos)
      exact ⟨hQS_pos, hratio⟩
  -- Apply to `S = Finset.univ`
  have huniv_pos : 0 < Q Finset.univ := (hind Finset.univ.card Finset.univ rfl).1
  have hcard_pos : 0 < (Ω_set.filter (fun ω => ∀ j ∈ (Finset.univ : Finset I), ¬ ev j ω)).card := by
    dsimp only [Q] at huniv_pos
    exact_mod_cast huniv_pos
  rcases Finset.card_pos.mp hcard_pos with ⟨ω, hω⟩
  rcases Finset.mem_filter.mp hω with ⟨hωΩ, hωavoid⟩
  exact ⟨ω, hωΩ, fun i => hωavoid i (Finset.mem_univ i)⟩

end ClusterExpansion

/-- Proof of the conditional cluster-expansion and 4-clique contract (`LinearDP.Contracts.ClusterExpansionContract`). -/
theorem foundations_cluster_expansion : LinearDP.Contracts.ClusterExpansionContract := by
  refine ⟨?_, ?_⟩
  · intro Ω I _ _ _ Ω_set adj _ ev _ p w hΩ hirr hsym hp hw hcond hce
    exact conditional_cluster_expansion Ω_set adj ev p w hΩ hirr hsym hp hw hcond hce
  · intro I _ adj _ w W K₁ K₂ K₃ K₄ hw hW hK₁ hK₂ hK₃ hK₄
    exact indepPoly_four_cliques hw hW hK₁ hK₂ hK₃ hK₄

end LinearDP.Foundations
