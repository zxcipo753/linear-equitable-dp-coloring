module

public import LinearDP.Contracts

@[expose] public section

/-!
# Quota Matroid and Rado's Transversal Criterion (Lemma 1 & Eq. (2))

Proves `LinearDP.Contracts.QuotaRadoContract`:
1. Basic hereditary independence and rank monotonicity of the quota matroid
   on `Slot ℕ m = ℕ × Fin m`.
2. Rank lower bound `ρ(U) ≥ min ((m - 1) * k + r) (|U| - (k - r))`.
3. Loop characterization, loop count `≤ k - r`, and loop closure.
4. Rado's transversal criterion for extending an independent slot set `P`.
-/

namespace LinearDP.Foundations

open LinearDP.Contracts

section QuotaMatroid

variable {C : Type} [DecidableEq C]

lemma mem_colorGroup_iff {m : ℕ} {c : C} {e : Slot C m} :
    e ∈ colorGroup m c ↔ e.1 = c := by
  simp only [colorGroup, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    rfl
  · intro h
    cases e with
    | mk c' j =>
      simp only at h
      subst h
      exact ⟨j, rfl⟩

lemma card_colorGroup (m : ℕ) (c : C) : (colorGroup m c).card = m := by
  unfold colorGroup
  rw [Finset.card_image_of_injective]
  · simp
  · intro j₁ j₂ h
    exact congrArg Prod.snd h

lemma disjoint_colorGroup {m : ℕ} {c₁ c₂ : C} (h : c₁ ≠ c₂) :
    Disjoint (colorGroup m c₁) (colorGroup m c₂) := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  rw [mem_colorGroup_iff] at he₁ he₂
  exact h (he₁.symm.trans he₂)

lemma mem_fullGroups_iff {m : ℕ} {U : Finset (Slot C m)} {c : C} :
    c ∈ fullGroups m U ↔ c ∈ U.image Prod.fst ∧ colorGroup m c ⊆ U := by
  simp [fullGroups]

lemma mem_fullGroups_iff_subset {m : ℕ} (hm : 1 ≤ m) {U : Finset (Slot C m)} {c : C} :
    c ∈ fullGroups m U ↔ colorGroup m c ⊆ U := by
  rw [mem_fullGroups_iff]
  constructor
  · exact And.right
  · intro hsub
    refine ⟨?_, hsub⟩
    have hmem : (c, ⟨0, hm⟩) ∈ colorGroup m c := mem_colorGroup_iff.mpr rfl
    exact Finset.mem_image.mpr ⟨(c, ⟨0, hm⟩), hsub hmem, rfl⟩

lemma fullGroups_empty (m : ℕ) : fullGroups (C := C) m ∅ = ∅ := by
  simp [fullGroups]

lemma Fcount_empty (m : ℕ) : Fcount (C := C) m ∅ = 0 := by
  simp [Fcount, fullGroups_empty]

lemma quotaIndep_empty (m r : ℕ) : QuotaIndep (C := C) m r ∅ := by
  simp [QuotaIndep, Fcount_empty]

lemma fullGroups_mono {m : ℕ} {U V : Finset (Slot C m)} (hUV : U ⊆ V) :
    fullGroups m U ⊆ fullGroups m V := by
  intro c hc
  rw [mem_fullGroups_iff] at hc ⊢
  exact ⟨Finset.image_subset_image hUV hc.1, hc.2.trans hUV⟩

lemma Fcount_mono {m : ℕ} {U V : Finset (Slot C m)} (hUV : U ⊆ V) :
    Fcount m U ≤ Fcount m V :=
  Finset.card_le_card (fullGroups_mono hUV)

lemma quotaIndep_subset {m r : ℕ} {U V : Finset (Slot C m)}
    (hUV : U ⊆ V) (hV : QuotaIndep m r V) : QuotaIndep m r U :=
  (Fcount_mono hUV).trans hV

lemma quotaRank_eq_card_of_indep {m r : ℕ} {U : Finset (Slot C m)}
    (hU : QuotaIndep m r U) : quotaRank m r U = U.card := by
  unfold quotaRank
  have hsub : Fcount m U - r = 0 := Nat.sub_eq_zero_of_le hU
  rw [hsub, Nat.sub_zero]

lemma mul_Fcount_le_card (m : ℕ) (U : Finset (Slot C m)) :
    m * Fcount m U ≤ U.card := by
  have hsub : (fullGroups m U).biUnion (colorGroup m) ⊆ U := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨c, hc, hec⟩
    exact (mem_fullGroups_iff.mp hc).2 hec
  have hcard : ((fullGroups m U).biUnion (colorGroup m)).card = m * Fcount m U := by
    rw [Finset.card_biUnion]
    · simp only [card_colorGroup, Finset.sum_const, smul_eq_mul, Fcount, Nat.mul_comm]
    · intro c₁ _ c₂ _ hne
      exact disjoint_colorGroup hne
  rw [← hcard]
  exact Finset.card_le_card hsub

lemma Fcount_sub_le_card_sub {m : ℕ} {U V : Finset (Slot C m)} (hUV : U ⊆ V) :
    Fcount m V - Fcount m U ≤ V.card - U.card := by
  classical
  have hfg : fullGroups m U ⊆ fullGroups m V := fullGroups_mono hUV
  have hdiff_fg : Fcount m V - Fcount m U = (fullGroups m V \ fullGroups m U).card := by
    unfold Fcount
    rw [Finset.card_sdiff_of_subset hfg]
  have hdiff_UV : V.card - U.card = (V \ U).card := by
    rw [Finset.card_sdiff_of_subset hUV]
  rw [hdiff_fg, hdiff_UV]
  have hex : ∀ c ∈ fullGroups m V \ fullGroups m U, ∃ e ∈ V \ U, e.1 = c := by
    intro c hc
    rcases Finset.mem_sdiff.mp hc with ⟨hcV, hcU⟩
    rcases mem_fullGroups_iff.mp hcV with ⟨hcimgV, hsubV⟩
    have hnot : ¬ colorGroup m c ⊆ U := by
      intro hsubU
      apply hcU
      rw [mem_fullGroups_iff]
      refine ⟨?_, hsubU⟩
      rcases Finset.mem_image.mp hcimgV with ⟨e₀, _, rfl⟩
      have he₀ : e₀ ∈ colorGroup m e₀.1 := mem_colorGroup_iff.mpr rfl
      exact Finset.mem_image.mpr ⟨e₀, hsubU he₀, rfl⟩
    rcases Finset.not_subset.mp hnot with ⟨e, hec, heU⟩
    exact ⟨e, Finset.mem_sdiff.mpr ⟨hsubV hec, heU⟩, mem_colorGroup_iff.mp hec⟩
  have hsub_img : fullGroups m V \ fullGroups m U ⊆ (V \ U).image Prod.fst := by
    intro c hc
    rcases hex c hc with ⟨e, heVU, rfl⟩
    exact Finset.mem_image_of_mem Prod.fst heVU
  exact (Finset.card_le_card hsub_img).trans Finset.card_image_le

lemma quotaRank_mono {m r : ℕ} {U V : Finset (Slot C m)} (hUV : U ⊆ V) :
    quotaRank m r U ≤ quotaRank m r V := by
  unfold quotaRank
  have h1 : Fcount m U ≤ Fcount m V := Fcount_mono hUV
  have h2 : Fcount m V - Fcount m U ≤ V.card - U.card := Fcount_sub_le_card_sub hUV
  have h3 : U.card ≤ V.card := Finset.card_le_card hUV
  omega

lemma quotaRank_lower_bound {m k r : ℕ} (hm : 1 ≤ m) (_hk : 1 ≤ k) (_hr : 1 ≤ r) (hrk : r ≤ k)
    (U : Finset (Slot C m)) :
    min ((m - 1) * k + r) (U.card - (k - r)) ≤ quotaRank m r U := by
  unfold quotaRank
  by_cases hFk : Fcount m U ≤ k
  · refine le_trans (min_le_right _ _) ?_
    omega
  · refine le_trans (min_le_left _ _) ?_
    have hmul : m * Fcount m U ≤ U.card := mul_Fcount_le_card m U
    have hklt : k < Fcount m U := Nat.lt_of_not_ge hFk
    have hm1 : (m - 1) * k ≤ (m - 1) * Fcount m U :=
      Nat.mul_le_mul_left (m - 1) (Nat.le_of_lt hklt)
    have hsplit : m * Fcount m U = (m - 1) * Fcount m U + Fcount m U := by
      rw [← Nat.succ_mul]
      congr 1
      omega
    omega

lemma Fcount_eq_card_of_one (U : Finset (Slot C 1)) : Fcount 1 U = U.card := by
  have hsub : fullGroups 1 U = U.image Prod.fst := by
    ext c
    rw [mem_fullGroups_iff]
    constructor
    · exact And.left
    · intro hc
      refine ⟨hc, ?_⟩
      rcases Finset.mem_image.mp hc with ⟨⟨c', j'⟩, hj', rfl⟩
      intro ⟨c'', j''⟩ he
      have hc'' : c'' = c' := mem_colorGroup_iff.mp he
      have hj : j'' = j' := Subsingleton.elim j'' j'
      subst hc''
      subst hj
      exact hj'
  unfold Fcount
  rw [hsub]
  apply Finset.card_image_of_injective
  intro ⟨c₁, j₁⟩ ⟨c₂, j₂⟩ h
  simp only at h
  subst h
  exact congrArg (Prod.mk c₁) (Subsingleton.elim j₁ j₂)

lemma fullGroups_insert_eq_or_insert {m : ℕ} (hm : 1 ≤ m) {P : Finset (Slot C m)}
    {e : Slot C m} (he : e ∉ P) :
    (colorGroup m e.1 ⊆ insert e P ∧
      fullGroups m (insert e P) = insert e.1 (fullGroups m P) ∧
      e.1 ∉ fullGroups m P) ∨
    (¬ colorGroup m e.1 ⊆ insert e P ∧
      fullGroups m (insert e P) = fullGroups m P) := by
  have he_not_fg : e.1 ∉ fullGroups m P := by
    intro hmem
    have hsub := (mem_fullGroups_iff_subset hm).mp hmem
    exact he (hsub (mem_colorGroup_iff.mpr rfl))
  by_cases hsub : colorGroup m e.1 ⊆ insert e P
  · left
    refine ⟨hsub, ?_, he_not_fg⟩
    ext c
    rw [mem_fullGroups_iff_subset hm, Finset.mem_insert, mem_fullGroups_iff_subset hm]
    constructor
    · intro hc
      by_cases hce : c = e.1
      · exact Or.inl hce
      · right
        intro x hx
        have hx' : x ∈ insert e P := hc hx
        rcases Finset.mem_insert.mp hx' with rfl | hxP
        · exact (hce (mem_colorGroup_iff.mp hx).symm).elim
        · exact hxP
    · rintro (rfl | hc)
      · exact hsub
      · exact hc.trans (Finset.subset_insert e P)
  · right
    refine ⟨hsub, ?_⟩
    ext c
    rw [mem_fullGroups_iff_subset hm, mem_fullGroups_iff_subset hm]
    constructor
    · intro hc
      have hce : c ≠ e.1 := fun heq => hsub (heq ▸ hc)
      intro x hx
      rcases Finset.mem_insert.mp (hc hx) with rfl | hxP
      · exact (hce (mem_colorGroup_iff.mp hx).symm).elim
      · exact hxP
    · intro hc
      exact hc.trans (Finset.subset_insert e P)

lemma not_quotaIndep_insert_iff {m r : ℕ} (hm : 1 ≤ m) {P : Finset (Slot C m)}
    (hP : QuotaIndep m r P) {e : Slot C m} (he : e ∉ P) :
    ¬ QuotaIndep m r (insert e P) ↔ Fcount m P = r ∧ colorGroup m e.1 ⊆ insert e P := by
  unfold QuotaIndep Fcount at hP ⊢
  rcases fullGroups_insert_eq_or_insert hm he with ⟨hsub, hfg, hnot⟩ | ⟨hnsub, hfg⟩
  · rw [hfg, Finset.card_insert_of_notMem hnot]
    constructor
    · intro hgt
      exact ⟨by omega, hsub⟩
    · rintro ⟨heq, _⟩
      omega
  · rw [hfg]
    constructor
    · intro hgt
      exact (hgt hP).elim
    · rintro ⟨_, hsub⟩
      exact (hnsub hsub).elim

lemma colorGroup_erase_subset_of_insert {m : ℕ} {P : Finset (Slot C m)} {e : Slot C m}
    (hsub : colorGroup m e.1 ⊆ insert e P) :
    (colorGroup m e.1).erase e ⊆ P := by
  intro x hx
  rcases Finset.mem_erase.mp hx with ⟨hne, hxc⟩
  rcases Finset.mem_insert.mp (hsub hxc) with rfl | hxP
  · exact (hne rfl).elim
  · exact hxP

lemma fst_mem_image_of_not_quotaIndep_insert {m r : ℕ} (hm2 : 2 ≤ m) {P : Finset (Slot C m)}
    (hP : QuotaIndep m r P) {e : Slot C m} (he : e ∉ P)
    (hdep : ¬ QuotaIndep m r (insert e P)) :
    e.1 ∈ P.image Prod.fst := by
  have hsub := ((not_quotaIndep_insert_iff (by omega) hP he).mp hdep).2
  have herase : (colorGroup m e.1).erase e ⊆ P := colorGroup_erase_subset_of_insert hsub
  have he_mem : e ∈ colorGroup m e.1 := mem_colorGroup_iff.mpr rfl
  have hcard : ((colorGroup m e.1).erase e).card = m - 1 := by
    rw [Finset.card_erase_of_mem he_mem, card_colorGroup]
  have hpos : 0 < ((colorGroup m e.1).erase e).card := by omega
  rcases Finset.card_pos.mp hpos with ⟨x, hx⟩
  have hxfst : x.1 = e.1 := mem_colorGroup_iff.mp (Finset.mem_of_mem_erase hx)
  exact Finset.mem_image.mpr ⟨x, herase hx, hxfst⟩

/-- Core matroid closure lemma for the quota matroid: adjoining a set `X` of elements
that are all loops over an independent set `I` does not raise the rank of any
superset `W ⊇ I`. -/
lemma quotaRank_union_loops_eq {m r : ℕ} (hm : 1 ≤ m) {I X W : Finset (Slot C m)}
    (hI : QuotaIndep m r I) (hIW : I ⊆ W)
    (hloops : ∀ e ∈ X, e ∉ I → ¬ QuotaIndep m r (insert e I)) :
    quotaRank m r (W ∪ X) = quotaRank m r W := by
  by_cases hXsub : X ⊆ W
  · rw [Finset.union_eq_left.mpr hXsub]
  · rcases Finset.not_subset.mp hXsub with ⟨e₀, he₀X, he₀W⟩
    have he₀I : e₀ ∉ I := fun h => he₀W (hIW h)
    have hdep₀ : ¬ QuotaIndep m r (insert e₀ I) := hloops e₀ he₀X he₀I
    have hFI : Fcount m I = r := ((not_quotaIndep_insert_iff hm hI he₀I).mp hdep₀).1
    by_cases hm1 : m = 1
    · subst hm1
      have hcardI : I.card = r := by simpa [Fcount_eq_card_of_one] using hFI
      have hcardW : r ≤ W.card := hcardI ▸ Finset.card_le_card hIW
      have hcardWX : r ≤ (W ∪ X).card :=
        hcardW.trans (Finset.card_le_card Finset.subset_union_left)
      unfold quotaRank
      rw [Fcount_eq_card_of_one, Fcount_eq_card_of_one]
      omega
    · have hm2 : 2 ≤ m := by omega
      let L' : Finset (Slot C m) := X \ W
      have hdisj : Disjoint W L' := Finset.disjoint_sdiff
      have hunion : W ∪ X = W ∪ L' := by
        ext x
        simp only [L', Finset.mem_union, Finset.mem_sdiff]
        tauto
      have hcard_union : (W ∪ X).card = W.card + L'.card := by
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hL'_props : ∀ e ∈ L', e ∉ I ∧ e ∉ W ∧ (colorGroup m e.1).erase e ⊆ I := by
        intro e he
        rcases Finset.mem_sdiff.mp he with ⟨heX, heW⟩
        have heI : e ∉ I := fun h => heW (hIW h)
        have hdep : ¬ QuotaIndep m r (insert e I) := hloops e heX heI
        have hsub : colorGroup m e.1 ⊆ insert e I :=
          ((not_quotaIndep_insert_iff hm hI heI).mp hdep).2
        exact ⟨heI, heW, colorGroup_erase_subset_of_insert hsub⟩
      have hinj : Set.InjOn Prod.fst (L' : Set (Slot C m)) := by
        intro e₁ he₁ e₂ he₂ hfst
        by_contra hne
        rcases hL'_props e₁ he₁ with ⟨_, _, herase₁⟩
        rcases hL'_props e₂ he₂ with ⟨he₂I, _, _⟩
        have he₂_mem : e₂ ∈ (colorGroup m e₁.1).erase e₁ := by
          rw [Finset.mem_erase]
          exact ⟨Ne.symm hne, mem_colorGroup_iff.mpr hfst.symm⟩
        exact he₂I (herase₁ he₂_mem)
      have hfg_eq : fullGroups m (W ∪ X) = fullGroups m W ∪ L'.image Prod.fst := by
        ext c
        rw [Finset.mem_union, mem_fullGroups_iff_subset hm, mem_fullGroups_iff_subset hm,
          Finset.mem_image]
        constructor
        · intro hsub
          by_cases hcW : colorGroup m c ⊆ W
          · exact Or.inl hcW
          · right
            rcases Finset.not_subset.mp hcW with ⟨e, hec, heW⟩
            have heWX : e ∈ W ∪ X := hsub hec
            have heX : e ∈ X := by
              rcases Finset.mem_union.mp heWX with hW | hX
              · exact (heW hW).elim
              · exact hX
            exact ⟨e, Finset.mem_sdiff.mpr ⟨heX, heW⟩, mem_colorGroup_iff.mp hec⟩
        · rintro (hcW | ⟨e, heL', rfl⟩)
          · exact hcW.trans Finset.subset_union_left
          · rcases hL'_props e heL' with ⟨_, _, herase⟩
            intro x hx
            by_cases hxe : x = e
            · subst hxe
              exact Finset.mem_union_right W (Finset.mem_sdiff.mp heL').1
            · exact Finset.mem_union_left X (hIW (herase (Finset.mem_erase.mpr ⟨hxe, hx⟩)))
      have hfg_disj : Disjoint (fullGroups m W) (L'.image Prod.fst) := by
        rw [Finset.disjoint_left]
        intro c hcW hcL'
        rcases Finset.mem_image.mp hcL' with ⟨e, heL', rfl⟩
        have hsubW : colorGroup m e.1 ⊆ W := (mem_fullGroups_iff_subset hm).mp hcW
        have heW : e ∉ W := (hL'_props e heL').2.1
        exact heW (hsubW (mem_colorGroup_iff.mpr rfl))
      have hF_union : Fcount m (W ∪ X) = Fcount m W + L'.card := by
        unfold Fcount
        rw [hfg_eq, Finset.card_union_of_disjoint hfg_disj, Finset.card_image_of_injOn hinj]
      have hFW : r ≤ Fcount m W := hFI ▸ Fcount_mono hIW
      unfold quotaRank
      rw [hcard_union, hF_union]
      omega

lemma loop_properties {m k r : ℕ} (hm : 1 ≤ m) (_hk : 1 ≤ k) (_hr : 1 ≤ r) (hrk : r ≤ k)
    (P : Finset (Slot C m)) (hP : QuotaIndep m r P) (hPcard : P.card < (m - 1) * k + r) :
    (∀ e : Slot C m, e ∉ P → (¬ QuotaIndep m r (insert e P) ↔ e ∈ allQuotaLoops m r P)) ∧
    (allQuotaLoops m r P).card ≤ k - r ∧
    (∀ W : Finset (Slot C m), P ⊆ W →
      quotaRank m r (W ∪ allQuotaLoops m r P) = quotaRank m r W) := by
  have hchar : ∀ e : Slot C m, e ∉ P →
      (¬ QuotaIndep m r (insert e P) ↔ e ∈ allQuotaLoops m r P) := by
    intro e he
    by_cases hm1 : m = 1
    · subst hm1
      have hcard_lt : P.card < r := by simpa using hPcard
      have hind : QuotaIndep 1 r (insert e P) := by
        unfold QuotaIndep
        rw [Fcount_eq_card_of_one, Finset.card_insert_of_notMem he]
        omega
      simp [allQuotaLoops, hind]
    · have hm2 : 2 ≤ m := by omega
      constructor
      · intro hdep
        unfold allQuotaLoops
        rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_product]
        exact ⟨⟨⟨fst_mem_image_of_not_quotaIndep_insert hm2 hP he hdep, Finset.mem_univ e.2⟩,
          he⟩, hdep⟩
      · intro hmem
        exact (Finset.mem_filter.mp hmem).2
  have hcard_loops : (allQuotaLoops m r P).card ≤ k - r := by
    by_cases hne : (allQuotaLoops m r P).Nonempty
    · by_cases hm1 : m = 1
      · subst hm1
        rcases hne with ⟨e, he⟩
        have heP : e ∉ P := (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).2
        have hdep : ¬ QuotaIndep 1 r (insert e P) := (Finset.mem_filter.mp he).2
        have hcard_lt : P.card < r := by simpa using hPcard
        exfalso
        apply hdep
        unfold QuotaIndep
        rw [Fcount_eq_card_of_one, Finset.card_insert_of_notMem heP]
        omega
      · have hm2 : 2 ≤ m := by omega
        let L := allQuotaLoops m r P
        rcases hne with ⟨e₀, he₀⟩
        have he₀P : e₀ ∉ P := (Finset.mem_sdiff.mp (Finset.mem_filter.mp he₀).1).2
        have hdep₀ : ¬ QuotaIndep m r (insert e₀ P) := (Finset.mem_filter.mp he₀).2
        have hFP : Fcount m P = r := ((not_quotaIndep_insert_iff hm hP he₀P).mp hdep₀).1
        have hL_props : ∀ e ∈ L, e ∉ P ∧ (colorGroup m e.1).erase e ⊆ P ∧
            e.1 ∉ fullGroups m P := by
          intro e he
          have heP : e ∉ P := (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).2
          have hdep : ¬ QuotaIndep m r (insert e P) := (Finset.mem_filter.mp he).2
          have hsub := ((not_quotaIndep_insert_iff hm hP heP).mp hdep).2
          have hnotfg : e.1 ∉ fullGroups m P := by
            intro hfg
            exact heP ((mem_fullGroups_iff_subset hm).mp hfg (mem_colorGroup_iff.mpr rfl))
          exact ⟨heP, colorGroup_erase_subset_of_insert hsub, hnotfg⟩
        have hinj : Set.InjOn Prod.fst (L : Set (Slot C m)) := by
          intro e₁ he₁ e₂ he₂ hfst
          by_contra hne12
          have herase₁ := (hL_props e₁ he₁).2.1
          have he₂P := (hL_props e₂ he₂).1
          have hmem : e₂ ∈ (colorGroup m e₁.1).erase e₁ :=
            Finset.mem_erase.mpr ⟨Ne.symm hne12, mem_colorGroup_iff.mpr hfst.symm⟩
          exact he₂P (herase₁ hmem)
        let A : Finset (Slot C m) := (fullGroups m P).biUnion (colorGroup m)
        let B : Finset (Slot C m) := L.biUnion (fun e => (colorGroup m e.1).erase e)
        have hAsub : A ⊆ P := by
          intro x hx
          rcases Finset.mem_biUnion.mp hx with ⟨c, hc, hxc⟩
          exact (mem_fullGroups_iff_subset hm).mp hc hxc
        have hBsub : B ⊆ P := by
          intro x hx
          rcases Finset.mem_biUnion.mp hx with ⟨e, he, hxe⟩
          exact (hL_props e he).2.1 hxe
        have hABdisj : Disjoint A B := by
          rw [Finset.disjoint_left]
          intro x hxA hxB
          rcases Finset.mem_biUnion.mp hxA with ⟨c, hc, hxc⟩
          rcases Finset.mem_biUnion.mp hxB with ⟨e, he, hxe⟩
          have hxc' : x.1 = c := mem_colorGroup_iff.mp hxc
          have hxe' : x.1 = e.1 := mem_colorGroup_iff.mp (Finset.mem_of_mem_erase hxe)
          have hce : e.1 = c := hxe'.symm.trans hxc'
          exact (hL_props e he).2.2 (hce ▸ hc)
        have hAcard : A.card = m * r := by
          dsimp only [A]
          rw [Finset.card_biUnion]
          · simp only [card_colorGroup, Finset.sum_const, smul_eq_mul]
            change Fcount m P * m = m * r
            rw [hFP, Nat.mul_comm]
          · intro c₁ _ c₂ _ hne12
            exact disjoint_colorGroup hne12
        have hBcard : B.card = (m - 1) * L.card := by
          dsimp only [B]
          rw [Finset.card_biUnion]
          · have hterm : ∀ e ∈ L, ((colorGroup m e.1).erase e).card = m - 1 := by
              intro e _
              rw [Finset.card_erase_of_mem (mem_colorGroup_iff.mpr rfl), card_colorGroup]
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
          · intro e₁ he₁ e₂ he₂ hne12
            have hfst_ne : e₁.1 ≠ e₂.1 := fun h => hne12 (hinj he₁ he₂ h)
            exact (disjoint_colorGroup hfst_ne).mono (Finset.erase_subset _ _)
              (Finset.erase_subset _ _)
        have hPge : m * r + (m - 1) * L.card ≤ P.card := by
          rw [← hAcard, ← hBcard, ← Finset.card_union_of_disjoint hABdisj]
          exact Finset.card_le_card (Finset.union_subset hAsub hBsub)
        have hmr : m * r = (m - 1) * r + r := by
          rw [← Nat.succ_mul]
          congr 1
          omega
        have hlt : (m - 1) * (r + L.card) < (m - 1) * k := by
          rw [Nat.mul_add]
          omega
        have hrL_lt : r + L.card < k := Nat.lt_of_mul_lt_mul_left hlt
        change L.card ≤ k - r
        omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  have hclosure : ∀ W : Finset (Slot C m), P ⊆ W →
      quotaRank m r (W ∪ allQuotaLoops m r P) = quotaRank m r W := by
    intro W hPW
    apply quotaRank_union_loops_eq hm hP hPW
    intro e he _
    exact (Finset.mem_filter.mp he).2
  exact ⟨hchar, hcard_loops, hclosure⟩

end QuotaMatroid

section Rado

/-- Rado's transversal criterion for extending an independent slot set `P` in the quota
matroid on `Slot ℕ m`, proved by strong induction on `V_rem.card`. -/
lemma rado_quota_transversal (ι : Type) [DecidableEq ι] (m r : ℕ) (hm : 1 ≤ m)
    (V_rem : Finset ι) (P : Finset (Slot ℕ m)) (B : ι → Finset (Slot ℕ m))
    (hP : QuotaIndep m r P)
    (hdisj : ∀ v ∈ V_rem, Disjoint P (B v))
    (hrado : ∀ S ⊆ V_rem, P.card + S.card ≤ quotaRank m r (P ∪ S.biUnion B)) :
    ∃ f : ι → Slot ℕ m,
      Set.InjOn f (V_rem : Set ι) ∧
      (∀ v ∈ V_rem, f v ∈ B v) ∧
      QuotaIndep m r (P ∪ V_rem.image f) := by
  classical
  -- Strong induction on `n = V_rem.card`
  suffices hmain : ∀ (n : ℕ) (V_rem : Finset ι), V_rem.card = n →
      ∀ (P : Finset (Slot ℕ m)) (B : ι → Finset (Slot ℕ m)),
        QuotaIndep m r P →
        (∀ v ∈ V_rem, Disjoint P (B v)) →
        (∀ S ⊆ V_rem, P.card + S.card ≤ quotaRank m r (P ∪ S.biUnion B)) →
        ∃ f : ι → Slot ℕ m,
          Set.InjOn f (V_rem : Set ι) ∧
          (∀ v ∈ V_rem, f v ∈ B v) ∧
          QuotaIndep m r (P ∪ V_rem.image f) from
    hmain V_rem.card V_rem rfl P B hP hdisj hrado
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V_rem hcard P B hP hdisj hrado
    by_cases hVempty : V_rem = ∅
    · subst hVempty
      refine ⟨fun _ => (0, ⟨0, hm⟩), ?_, ?_, ?_⟩
      · simp
      · simp
      · simpa using hP
    · have hVne : V_rem.Nonempty := Finset.nonempty_iff_ne_empty.mpr hVempty
      -- Check if there exists a nonempty proper tight subset `S ⊂ V_rem`
      by_cases htight : ∃ S ⊆ V_rem, S.Nonempty ∧ S.card < V_rem.card ∧
          P.card + S.card = quotaRank m r (P ∪ S.biUnion B)
      · rcases htight with ⟨S, hSV, hSne, hSlt, hSeq⟩
        have hSn : S.card < n := hcard ▸ hSlt
        obtain ⟨fS, hInjS, hMemS, hIndS⟩ :=
          ih S.card hSn S rfl P B hP (fun v hv => hdisj v (hSV hv))
            (fun T hTS => hrado T (hTS.trans hSV))
        let I : Finset (Slot ℕ m) := P ∪ S.image fS
        have hdisjPI : Disjoint P (S.image fS) := by
          rw [Finset.disjoint_right]
          intro e he
          rcases Finset.mem_image.mp he with ⟨v, hvS, rfl⟩
          exact Finset.disjoint_right.mp (hdisj v (hSV hvS)) (hMemS v hvS)
        have hIcard : I.card = P.card + S.card := by
          dsimp only [I]
          rw [Finset.card_union_of_disjoint hdisjPI, Finset.card_image_of_injOn hInjS]
        let X : Finset (Slot ℕ m) := P ∪ S.biUnion B
        have hIX : I ⊆ X := by
          apply Finset.union_subset Finset.subset_union_left
          intro e he
          rcases Finset.mem_image.mp he with ⟨v, hvS, rfl⟩
          exact Finset.mem_union_right P (Finset.mem_biUnion.mpr ⟨v, hvS, hMemS v hvS⟩)
        have hloopsX : ∀ e ∈ X, e ∉ I → ¬ QuotaIndep m r (insert e I) := by
          intro e heX heI hind
          have hsub : insert e I ⊆ X := Finset.insert_subset heX hIX
          have hle : quotaRank m r (insert e I) ≤ quotaRank m r X := quotaRank_mono hsub
          rw [quotaRank_eq_card_of_indep hind, Finset.card_insert_of_notMem heI, hIcard] at hle
          have hXeq : quotaRank m r X = P.card + S.card := hSeq.symm
          omega
        let V' : Finset ι := V_rem \ S
        have hV'lt : V'.card < n := by
          have hpos : 0 < S.card := hSne.card_pos
          have hsub : V'.card = V_rem.card - S.card := Finset.card_sdiff_of_subset hSV
          omega
        let B' : ι → Finset (Slot ℕ m) := fun v => B v \ I
        have hdisj' : ∀ v ∈ V', Disjoint I (B' v) := fun _ _ => Finset.disjoint_sdiff
        have hrado' : ∀ T ⊆ V', I.card + T.card ≤ quotaRank m r (I ∪ T.biUnion B') := by
          intro T hTV'
          have hTsubV : T ⊆ V_rem := hTV'.trans Finset.sdiff_subset
          have hSTdisj : Disjoint S T :=
            Finset.disjoint_sdiff.mono_right hTV'
          have hSTsub : S ∪ T ⊆ V_rem := Finset.union_subset hSV hTsubV
          have hW_eq : I ∪ T.biUnion B' = I ∪ T.biUnion B := by
            ext e
            simp only [B', Finset.mem_union, Finset.mem_biUnion, Finset.mem_sdiff]
            constructor
            · rintro (hI' | ⟨v, hvT, heB, _⟩)
              · exact Or.inl hI'
              · exact Or.inr ⟨v, hvT, heB⟩
            · rintro (hI' | ⟨v, hvT, heB⟩)
              · exact Or.inl hI'
              · by_cases heI : e ∈ I
                · exact Or.inl heI
                · exact Or.inr ⟨v, hvT, heB, heI⟩
          have hWX_eq : (I ∪ T.biUnion B) ∪ X = P ∪ (S ∪ T).biUnion B := by
            ext e
            simp only [I, X, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
            constructor
            · rintro (((hPe | ⟨v, hvS, rfl⟩) | ⟨v, hvT, heB⟩) | (hPe | ⟨v, hvS, heB⟩))
              · exact Or.inl hPe
              · exact Or.inr ⟨v, Or.inl hvS, hMemS v hvS⟩
              · exact Or.inr ⟨v, Or.inr hvT, heB⟩
              · exact Or.inl hPe
              · exact Or.inr ⟨v, Or.inl hvS, heB⟩
            · rintro (hPe | ⟨v, hvS | hvT, heB⟩)
              · exact Or.inl (Or.inl (Or.inl hPe))
              · exact Or.inr (Or.inr ⟨v, hvS, heB⟩)
              · exact Or.inl (Or.inr ⟨v, hvT, heB⟩)
          have hcl : quotaRank m r ((I ∪ T.biUnion B) ∪ X) =
              quotaRank m r (I ∪ T.biUnion B) :=
            quotaRank_union_loops_eq hm hIndS Finset.subset_union_left hloopsX
          rw [hW_eq, ← hcl, hWX_eq, hIcard, Nat.add_assoc,
            ← Finset.card_union_of_disjoint hSTdisj]
          exact hrado (S ∪ T) hSTsub
        obtain ⟨fT, hInjT, hMemT, hIndT⟩ := ih V'.card hV'lt V' rfl I B' hIndS hdisj' hrado'
        let f : ι → Slot ℕ m := fun v => if v ∈ S then fS v else fT v
        refine ⟨f, ?_, ?_, ?_⟩
        · intro u hu v hv huv
          by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
          · simp only [f, huS, hvS, ↓reduceIte] at huv
            exact hInjS huS hvS huv
          · simp only [f, huS, hvS, ↓reduceIte] at huv
            have hvV' : v ∈ V' := Finset.mem_sdiff.mpr ⟨hv, hvS⟩
            have hnotI : fT v ∉ I := (Finset.mem_sdiff.mp (hMemT v hvV')).2
            exfalso
            apply hnotI
            rw [← huv]
            exact Finset.mem_union_right P (Finset.mem_image_of_mem fS huS)
          · simp only [f, huS, hvS, ↓reduceIte] at huv
            have huV' : u ∈ V' := Finset.mem_sdiff.mpr ⟨hu, huS⟩
            have hnotI : fT u ∉ I := (Finset.mem_sdiff.mp (hMemT u huV')).2
            exfalso
            apply hnotI
            rw [huv]
            exact Finset.mem_union_right P (Finset.mem_image_of_mem fS hvS)
          · simp only [f, huS, hvS, ↓reduceIte] at huv
            exact hInjT (Finset.mem_sdiff.mpr ⟨hu, huS⟩) (Finset.mem_sdiff.mpr ⟨hv, hvS⟩) huv
        · intro v hv
          by_cases hvS : v ∈ S
          · simp only [f, hvS, ↓reduceIte]
            exact hMemS v hvS
          · simp only [f, hvS, ↓reduceIte]
            exact (Finset.mem_sdiff.mp (hMemT v (Finset.mem_sdiff.mpr ⟨hv, hvS⟩))).1
        · have himg : P ∪ V_rem.image f = I ∪ V'.image fT := by
            ext e
            simp only [I, V', f, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff]
            constructor
            · rintro (hPe | ⟨v, hvV, rfl⟩)
              · exact Or.inl (Or.inl hPe)
              · by_cases hvS : v ∈ S
                · simp only [hvS, ↓reduceIte]
                  exact Or.inl (Or.inr ⟨v, hvS, rfl⟩)
                · simp only [hvS, ↓reduceIte]
                  exact Or.inr ⟨v, ⟨hvV, hvS⟩, rfl⟩
            · rintro ((hPe | ⟨v, hvS, rfl⟩) | ⟨v, ⟨hvV, hvS⟩, rfl⟩)
              · exact Or.inl hPe
              · refine Or.inr ⟨v, hSV hvS, ?_⟩
                simp [hvS]
              · refine Or.inr ⟨v, hvV, ?_⟩
                simp [hvS]
          rw [himg]
          exact hIndT
      · -- No nonempty proper tight subset: pick any `v₀ ∈ V_rem` and a nonloop `e₀ ∈ B v₀`
        rcases hVne with ⟨v₀, hv₀⟩
        have hrado_v₀ : P.card + 1 ≤ quotaRank m r (P ∪ B v₀) := by
          have := hrado {v₀} (Finset.singleton_subset_iff.mpr hv₀)
          simpa using this
        have hex_nonloop : ∃ e₀ ∈ B v₀, QuotaIndep m r (insert e₀ P) := by
          by_contra hall
          push Not at hall
          have hcl : quotaRank m r (P ∪ B v₀) = quotaRank m r P :=
            quotaRank_union_loops_eq hm hP Finset.Subset.rfl (fun e he _ => hall e he)
          rw [hcl, quotaRank_eq_card_of_indep hP] at hrado_v₀
          omega
        rcases hex_nonloop with ⟨e₀, he₀B, hIndP'⟩
        have he₀P : e₀ ∉ P := Finset.disjoint_right.mp (hdisj v₀ hv₀) he₀B
        let V' : Finset ι := V_rem.erase v₀
        have hV'lt : V'.card < n := by
          rw [← hcard]
          exact Finset.card_erase_lt_of_mem hv₀
        let P' : Finset (Slot ℕ m) := insert e₀ P
        let B' : ι → Finset (Slot ℕ m) := fun v => (B v).erase e₀
        have hdisj' : ∀ v ∈ V', Disjoint P' (B' v) := by
          intro v hv
          rw [Finset.disjoint_left]
          intro e heP' heB'
          rcases Finset.mem_erase.mp heB' with ⟨hne, heB⟩
          rcases Finset.mem_insert.mp heP' with rfl | heP
          · exact hne rfl
          · exact Finset.disjoint_left.mp (hdisj v (Finset.mem_of_mem_erase hv)) heP heB
        have hrado' : ∀ T ⊆ V', P'.card + T.card ≤ quotaRank m r (P' ∪ T.biUnion B') := by
          intro T hTV'
          by_cases hTe : T = ∅
          · subst hTe
            simp only [Finset.card_empty, Nat.add_zero, Finset.biUnion_empty, Finset.union_empty]
            rw [quotaRank_eq_card_of_indep hIndP']
          · have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hTe
            have hTV : T ⊆ V_rem := hTV'.trans (Finset.erase_subset v₀ V_rem)
            have hTlt : T.card < V_rem.card :=
              (Finset.card_le_card hTV').trans_lt (Finset.card_erase_lt_of_mem hv₀)
            have hTle : P.card + T.card ≤ quotaRank m r (P ∪ T.biUnion B) := hrado T hTV
            have hTne_eq : P.card + T.card ≠ quotaRank m r (P ∪ T.biUnion B) :=
              fun heq => htight ⟨T, hTV, hTne, hTlt, heq⟩
            have hTstrict : P.card + 1 + T.card ≤ quotaRank m r (P ∪ T.biUnion B) := by omega
            have hsub : P ∪ T.biUnion B ⊆ P' ∪ T.biUnion B' := by
              intro e he
              by_cases hee₀ : e = e₀
              · rw [hee₀]
                exact Finset.mem_union_left _ (Finset.mem_insert_self e₀ P)
              · rcases Finset.mem_union.mp he with hPe | hBe
                · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hPe)
                · rcases Finset.mem_biUnion.mp hBe with ⟨v, hvT, heBv⟩
                  exact Finset.mem_union_right _
                    (Finset.mem_biUnion.mpr ⟨v, hvT, Finset.mem_erase.mpr ⟨hee₀, heBv⟩⟩)
            have hP'card : P'.card = P.card + 1 := Finset.card_insert_of_notMem he₀P
            rw [hP'card]
            exact hTstrict.trans (quotaRank_mono hsub)
        obtain ⟨f', hInj', hMem', hInd'⟩ := ih V'.card hV'lt V' rfl P' B' hIndP' hdisj' hrado'
        let f : ι → Slot ℕ m := fun v => if v = v₀ then e₀ else f' v
        refine ⟨f, ?_, ?_, ?_⟩
        · intro u hu v hv huv
          by_cases hu0 : u = v₀ <;> by_cases hv0 : v = v₀
          · exact hu0.trans hv0.symm
          · simp only [f, hu0, hv0, ↓reduceIte] at huv
            have hv' : v ∈ V' := Finset.mem_erase.mpr ⟨hv0, hv⟩
            have hne : f' v ≠ e₀ := (Finset.mem_erase.mp (hMem' v hv')).1
            exact (hne huv.symm).elim
          · simp only [f, hu0, hv0, ↓reduceIte] at huv
            have hu' : u ∈ V' := Finset.mem_erase.mpr ⟨hu0, hu⟩
            have hne : f' u ≠ e₀ := (Finset.mem_erase.mp (hMem' u hu')).1
            exact (hne huv).elim
          · simp only [f, hu0, hv0, ↓reduceIte] at huv
            exact hInj' (Finset.mem_erase.mpr ⟨hu0, hu⟩) (Finset.mem_erase.mpr ⟨hv0, hv⟩) huv
        · intro v hv
          by_cases hv0 : v = v₀
          · subst hv0
            simpa [f] using he₀B
          · simp only [f, hv0, ↓reduceIte]
            exact Finset.mem_of_mem_erase (hMem' v (Finset.mem_erase.mpr ⟨hv0, hv⟩))
        · have himg : P ∪ V_rem.image f = P' ∪ V'.image f' := by
            ext e
            simp only [P', V', f, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
              Finset.mem_erase]
            constructor
            · rintro (hPe | ⟨v, hvV, rfl⟩)
              · exact Or.inl (Or.inr hPe)
              · by_cases hv0 : v = v₀
                · simp [hv0]
                · simp only [hv0, ↓reduceIte]
                  exact Or.inr ⟨v, ⟨hv0, hvV⟩, rfl⟩
            · rintro ((rfl | hPe) | ⟨v, ⟨hv0, hvV⟩, rfl⟩)
              · refine Or.inr ⟨v₀, hv₀, ?_⟩
                simp
              · exact Or.inl hPe
              · refine Or.inr ⟨v, hvV, ?_⟩
                simp [hv0]
          rw [himg]
          exact hInd'

end Rado

/-- Proof of the quota-matroid and Rado transversal contract (`LinearDP.Contracts.QuotaRadoContract`). -/
theorem foundations_quota_rado : LinearDP.Contracts.QuotaRadoContract := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m r
    exact quotaIndep_empty m r
  · intro m r U V hUV hV
    exact quotaIndep_subset hUV hV
  · intro m r U V hUV
    exact quotaRank_mono hUV
  · intro m r U hU
    exact quotaRank_eq_card_of_indep hU
  · intro m k r hm hk hr hrk U
    exact quotaRank_lower_bound hm hk hr hrk U
  · intro m k r hm hk hr hrk P hP hPcard
    exact loop_properties hm hk hr hrk P hP hPcard
  · intro ι _ m r hm V_rem P B hP hdisj hrado
    exact rado_quota_transversal ι m r hm V_rem P B hP hdisj hrado

end LinearDP.Foundations
