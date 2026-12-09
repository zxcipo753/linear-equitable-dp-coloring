module

public import LinearDP.Contracts

@[expose] public section

/-!
# Auxiliary Reductions and KKX Example 5 Lower Bound

Proves `LinearDP.Contracts.AuxReductionsContract`:
1. Edgeless graphs `⊥` on `Fin n` are SEDP `k`-colorable for every `k ≥ 1`.
2. KKX Example 5 (`K_{Δ,Δ}` with successor matching mod `2Δ`): for every `Δ ≥ 1`,
   there is a graph with `maxDegree ≤ Δ` that is not EDP `(2Δ)`-colorable.
3. Padding `1 ≤ n ≤ k` to `k` vertices reduces SEDP on `Fin n` to SEDP on `Fin k`.
4. Padding `n` to `N = cap n k * k` reduces EDP on `Fin n` to SEDP on `Fin N`.
-/

namespace LinearDP.Foundations

open LinearDP.SpecGate
open LinearDP.Contracts

section EdgelessSEDP

/-- Greedy injective list coloring on any finite set of size at most `k`
when every vertex has a `k`-element list over `ℕ`. -/
lemma exists_inj_list_coloring {α : Type*} [DecidableEq α]
    (V : Finset α) (L : α → Finset ℕ) (k : ℕ)
    (hV : V.card ≤ k) (hL : ∀ v ∈ V, (L v).card = k) :
    ∃ f : α → ℕ, (∀ v ∈ V, f v ∈ L v) ∧ Set.InjOn f (V : Set α) := by
  induction V using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0, by simp, by simp⟩
  | insert a s ha ih =>
    have hs_card : s.card < k := by
      rw [Finset.card_insert_of_notMem ha] at hV
      omega
    obtain ⟨f, hf_mem, hf_inj⟩ :=
      ih (Nat.le_of_lt hs_card) (fun v hv => hL v (Finset.mem_insert_of_mem hv))
    have himg_lt : (s.image f).card < (L a).card := by
      rw [hL a (Finset.mem_insert_self a s)]
      exact lt_of_le_of_lt Finset.card_image_le hs_card
    have hdiff_ne : (L a \ s.image f).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : L a ⊆ s.image f := Finset.sdiff_eq_empty_iff_subset.mp hempty
      exact not_lt_of_ge (Finset.card_le_card hsub) himg_lt
    rcases hdiff_ne with ⟨c, hc⟩
    rcases Finset.mem_sdiff.mp hc with ⟨hcL, hcs⟩
    let f' : α → ℕ := fun v => if v = a then c else f v
    refine ⟨f', ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvs
      · simpa [f'] using hcL
      · have hva : v ≠ a := fun h => ha (h ▸ hvs)
        simp only [f', hva, ↓reduceIte]
        exact hf_mem v hvs
    · intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with rfl | hus <;>
      rcases Finset.mem_insert.mp hv with hveq | hvs
      · exact hveq.symm
      · have hva : v ≠ u := fun h => ha (h ▸ hvs)
        simp only [f', ↓reduceIte, hva] at huv
        exfalso
        exact hcs (Finset.mem_image.mpr ⟨v, hvs, huv.symm⟩)
      · have hua : u ≠ a := fun h => ha (h ▸ hus)
        simp only [f', hua, ↓reduceIte, hveq] at huv
        exfalso
        exact hcs (Finset.mem_image.mpr ⟨u, hus, huv⟩)
      · have hua : u ≠ a := fun h => ha (h ▸ hus)
        have hva : v ≠ a := fun h => ha (h ▸ hvs)
        simp only [f', hua, hva, ↓reduceIte] at huv
        exact hf_inj hus hvs huv

/-- Every edgeless graph on `Fin n` is SEDP `k`-colorable for `k ≥ 1`. -/
lemma edgeless_sedp (n k : ℕ) (hk : 1 ≤ k) :
    SEDPColorable (⊥ : SimpleGraph (Fin n)) k := by
  intro H
  by_cases hn : n = 0
  · subst hn
    refine ⟨Fin.elim0, ⟨⟨fun v => Fin.elim0 v, fun u _ h => h.elim⟩, fun c => ?_⟩, ?_⟩
    · simp [KCover.colorClass]
    · simp [KCover.fullColors]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hk_pos : 0 < k := by omega
    let m : ℕ := cap n k
    let r : ℕ := rem n k
    have hm_pos : 0 < m := cap_pos hn_pos hk_pos
    have hnm : n ≤ m * k := cap_mul_ge hk_pos
    have hsplit : (m - 1) * k + r = n := mul_cap_add_rem hn_pos hk_pos
    let block : Fin m → Finset (Fin n) :=
      fun j => Finset.univ.filter (fun v : Fin n => v.val / k = j.val)
    have hblock_le : ∀ j : Fin m, (block j).card ≤ k := by
      intro j
      have hinj : Set.InjOn (fun v : Fin n => v.val % k) (block j : Set (Fin n)) := by
        intro u hu v hv hmod
        dsimp only at hmod
        have hu_div : u.val / k = j.val := (Finset.mem_filter.mp hu).2
        have hv_div : v.val / k = j.val := (Finset.mem_filter.mp hv).2
        have h1 := Nat.div_add_mod u.val k
        have h2 := Nat.div_add_mod v.val k
        rw [hu_div] at h1
        rw [hv_div] at h2
        exact Fin.ext (by omega)
      have hsub : (block j).image (fun v : Fin n => v.val % k) ⊆ Finset.range k := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨v, _, rfl⟩
        exact Finset.mem_range.mpr (Nat.mod_lt v.val hk_pos)
      calc
        (block j).card = ((block j).image (fun v : Fin n => v.val % k)).card :=
          (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range k).card := Finset.card_le_card hsub
        _ = k := Finset.card_range k
    let j_last : Fin m := ⟨m - 1, by omega⟩
    have hlast_le : (block j_last).card ≤ r := by
      have hinj : Set.InjOn (fun v : Fin n => v.val - (m - 1) * k) (block j_last : Set (Fin n)) := by
        intro u hu v hv hsub_eq
        dsimp only at hsub_eq
        have hu_div : u.val / k = m - 1 := (Finset.mem_filter.mp hu).2
        have hv_div : v.val / k = m - 1 := (Finset.mem_filter.mp hv).2
        have hu_ge : (m - 1) * k ≤ u.val := by
          have := Nat.mul_div_le u.val k
          rw [hu_div, Nat.mul_comm] at this
          exact this
        have hv_ge : (m - 1) * k ≤ v.val := by
          have := Nat.mul_div_le v.val k
          rw [hv_div, Nat.mul_comm] at this
          exact this
        exact Fin.ext (by omega)
      have hsub : (block j_last).image (fun v : Fin n => v.val - (m - 1) * k) ⊆ Finset.range r := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
        have hv_div : v.val / k = m - 1 := (Finset.mem_filter.mp hv).2
        have hv_ge : (m - 1) * k ≤ v.val := by
          have := Nat.mul_div_le v.val k
          rw [hv_div, Nat.mul_comm] at this
          exact this
        have hv_lt : v.val < n := v.isLt
        exact Finset.mem_range.mpr (by omega)
      calc
        (block j_last).card = ((block j_last).image (fun v : Fin n => v.val - (m - 1) * k)).card :=
          (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range r).card := Finset.card_le_card hsub
        _ = r := Finset.card_range r
    have hex_fb : ∀ j : Fin m, ∃ fb : Fin n → ℕ,
        (∀ v ∈ block j, fb v ∈ H.list v) ∧ Set.InjOn fb (block j : Set (Fin n)) :=
      fun j => exists_inj_list_coloring (block j) H.list k (hblock_le j) (fun v _ => H.list_card v)
    choose fb hfb_mem hfb_inj using hex_fb
    have hdiv_lt : ∀ v : Fin n, v.val / k < m := by
      intro v
      exact (Nat.div_lt_iff_lt_mul hk_pos).mpr (lt_of_lt_of_le v.isLt hnm)
    let f : Fin n → ℕ := fun v => fb ⟨v.val / k, hdiv_lt v⟩ v
    have hf_on_block : ∀ (j : Fin m) (v : Fin n), v ∈ block j → f v = fb j v := by
      intro j v hv
      have hdiv : v.val / k = j.val := (Finset.mem_filter.mp hv).2
      have hfin : (⟨v.val / k, hdiv_lt v⟩ : Fin m) = j := Fin.ext hdiv
      simp only [f, hfin]
    have hf_col : H.IsColoring f := by
      refine ⟨fun v => ?_, fun _ _ hadj => hadj.elim⟩
      have hv_mem : v ∈ block ⟨v.val / k, hdiv_lt v⟩ := by
        simp [block]
      exact hfb_mem ⟨v.val / k, hdiv_lt v⟩ v hv_mem
    have hcc_split : ∀ c : ℕ,
        (KCover.colorClass f c).card =
          ∑ j : Fin m, (KCover.colorClass f c ∩ block j).card := by
      intro c
      have heq : KCover.colorClass f c =
          (Finset.univ : Finset (Fin m)).biUnion (fun j => KCover.colorClass f c ∩ block j) := by
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter, block,
          Finset.mem_filter]
        constructor
        · intro hv
          exact ⟨⟨v.val / k, hdiv_lt v⟩, hv, rfl⟩
        · rintro ⟨_, hv, _⟩
          exact hv
      conv_lhs => rw [heq]
      rw [Finset.card_biUnion]
      intro j₁ _ j₂ _ hne
      change Disjoint (KCover.colorClass f c ∩ block j₁) (KCover.colorClass f c ∩ block j₂)
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      have h1 : v.val / k = j₁.val := (Finset.mem_filter.mp (Finset.mem_inter.mp hv₁).2).2
      have h2 : v.val / k = j₂.val := (Finset.mem_filter.mp (Finset.mem_inter.mp hv₂).2).2
      exact hne (Fin.ext (h1.symm.trans h2))
    have hcc_block_le : ∀ (c : ℕ) (j : Fin m), (KCover.colorClass f c ∩ block j).card ≤ 1 := by
      intro c j
      refine Finset.card_le_one.mpr ?_
      intro u hu v hv
      rcases Finset.mem_inter.mp hu with ⟨hu_cc, hu_b⟩
      rcases Finset.mem_inter.mp hv with ⟨hv_cc, hv_b⟩
      have hfu : f u = c := (Finset.mem_filter.mp hu_cc).2
      have hfv : f v = c := (Finset.mem_filter.mp hv_cc).2
      have hEq : fb j u = fb j v := by
        rw [← hf_on_block j u hu_b, ← hf_on_block j v hv_b, hfu, hfv]
      exact hfb_inj j hu_b hv_b hEq
    have hf_eq : H.IsEquitableColoring f := by
      refine ⟨hf_col, fun c => ?_⟩
      rw [Fintype.card_fin, hcc_split c]
      calc
        ∑ j : Fin m, (KCover.colorClass f c ∩ block j).card
          ≤ ∑ _j : Fin m, 1 := Finset.sum_le_sum (fun j _ => hcc_block_le c j)
        _ = m := by simp
    refine ⟨f, hf_eq, ?_⟩
    rw [Fintype.card_fin]
    have hfull_sub : KCover.fullColors k f ⊆ (block j_last).image f := by
      intro c hc
      have hcard_c : (KCover.colorClass f c).card = m := by
        have := (Finset.mem_filter.mp hc).2
        simpa [Fintype.card_fin, m] using this
      have hpos : 0 < (KCover.colorClass f c ∩ block j_last).card := by
        by_contra hzero
        have hz : (KCover.colorClass f c ∩ block j_last).card = 0 := by omega
        have hsum_eq :
            ∑ j : Fin m, (KCover.colorClass f c ∩ block j).card =
              (KCover.colorClass f c ∩ block j_last).card +
                ∑ j ∈ Finset.univ.erase j_last, (KCover.colorClass f c ∩ block j).card :=
          (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j_last)).symm
        have hrest_le :
            ∑ j ∈ Finset.univ.erase j_last, (KCover.colorClass f c ∩ block j).card ≤ m - 1 := by
          calc
            ∑ j ∈ Finset.univ.erase j_last, (KCover.colorClass f c ∩ block j).card
              ≤ ∑ _j ∈ Finset.univ.erase j_last, 1 :=
                Finset.sum_le_sum (fun j _ => hcc_block_le c j)
            _ = (Finset.univ.erase j_last).card := by simp
            _ = m - 1 := by simp
        rw [hcc_split c, hsum_eq, hz] at hcard_c
        omega
      rcases Finset.card_pos.mp hpos with ⟨v, hv⟩
      rcases Finset.mem_inter.mp hv with ⟨hv_cc, hv_b⟩
      exact Finset.mem_image.mpr ⟨v, hv_b, (Finset.mem_filter.mp hv_cc).2⟩
    calc
      (KCover.fullColors k f).card
        ≤ ((block j_last).image f).card := Finset.card_le_card hfull_sub
      _ ≤ (block j_last).card := Finset.card_image_le
      _ ≤ r := hlast_le

end EdgelessSEDP

section KKXExample5

/-- Complete bipartite graph `K_{Δ,Δ}` on `Fin (2 * Δ)` (vertices `< Δ` on the left,
`≥ Δ` on the right). -/
def kDeltaDelta (Δ : ℕ) : SimpleGraph (Fin (2 * Δ)) where
  Adj u v := (u.val < Δ ∧ Δ ≤ v.val) ∨ (Δ ≤ u.val ∧ v.val < Δ)
  symm := ⟨fun _ _ h => h.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩)⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

instance instDecidableRelKDeltaDelta (Δ : ℕ) : DecidableRel (kDeltaDelta Δ).Adj := by
  intro u v
  unfold kDeltaDelta
  infer_instance

lemma kDeltaDelta_maxDegree_le (Δ : ℕ) : (kDeltaDelta Δ).maxDegree ≤ Δ := by
  refine SimpleGraph.maxDegree_le_of_forall_degree_le _ Δ (fun u => ?_)
  rw [SimpleGraph.degree]
  by_cases hu : u.val < Δ
  · have hinj : Set.InjOn (fun v : Fin (2 * Δ) => v.val - Δ)
        (((kDeltaDelta Δ).neighborFinset u) : Set (Fin (2 * Δ))) := by
      intro v₁ hv₁ v₂ hv₂ hsub
      dsimp only at hsub
      have hadj₁ : (kDeltaDelta Δ).Adj u v₁ := (SimpleGraph.mem_neighborFinset _ _ _).mp hv₁
      have hadj₂ : (kDeltaDelta Δ).Adj u v₂ := (SimpleGraph.mem_neighborFinset _ _ _).mp hv₂
      have hv₁_ge : Δ ≤ v₁.val := by rcases hadj₁ with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
      have hv₂_ge : Δ ≤ v₂.val := by rcases hadj₂ with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
      exact Fin.ext (by omega)
    have hsub : ((kDeltaDelta Δ).neighborFinset u).image (fun v : Fin (2 * Δ) => v.val - Δ) ⊆
        Finset.range Δ := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
      have hadj : (kDeltaDelta Δ).Adj u v := (SimpleGraph.mem_neighborFinset _ _ _).mp hv
      have hv_ge : Δ ≤ v.val := by rcases hadj with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
      have hv_lt : v.val < 2 * Δ := v.isLt
      exact Finset.mem_range.mpr (by omega)
    calc
      ((kDeltaDelta Δ).neighborFinset u).card
        = (((kDeltaDelta Δ).neighborFinset u).image (fun v : Fin (2 * Δ) => v.val - Δ)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range Δ).card := Finset.card_le_card hsub
      _ = Δ := Finset.card_range Δ
  · have hinj : Set.InjOn (fun v : Fin (2 * Δ) => v.val)
        (((kDeltaDelta Δ).neighborFinset u) : Set (Fin (2 * Δ))) := by
      intro v₁ _ v₂ _ h
      exact Fin.ext h
    have hsub : ((kDeltaDelta Δ).neighborFinset u).image (fun v : Fin (2 * Δ) => v.val) ⊆
        Finset.range Δ := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
      have hadj : (kDeltaDelta Δ).Adj u v := (SimpleGraph.mem_neighborFinset _ _ _).mp hv
      have hv_lt : v.val < Δ := by rcases hadj with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
      exact Finset.mem_range.mpr hv_lt
    calc
      ((kDeltaDelta Δ).neighborFinset u).card
        = (((kDeltaDelta Δ).neighborFinset u).image (fun v : Fin (2 * Δ) => v.val)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range Δ).card := Finset.card_le_card hsub
      _ = Δ := Finset.card_range Δ

/-- KKX Example 5 `(2Δ)`-cover of `K_{Δ,Δ}`: forbid `a` on the left against `(a + 1) % (2Δ)`
on the right. -/
def kkxCover (Δ : ℕ) (hΔ : 1 ≤ Δ) : KCover (kDeltaDelta Δ) ℕ (2 * Δ) where
  list _ := Finset.range (2 * Δ)
  list_card _ := Finset.card_range (2 * Δ)
  bad u v a b :=
    (u.val < Δ ∧ Δ ≤ v.val ∧ a < 2 * Δ ∧ b = (a + 1) % (2 * Δ)) ∨
    (Δ ≤ u.val ∧ v.val < Δ ∧ b < 2 * Δ ∧ a = (b + 1) % (2 * Δ))
  bad_symm := by
    intro u v a b h
    rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inr ⟨h2, h1, h3, h4⟩
    · exact Or.inl ⟨h2, h1, h3, h4⟩
  bad_adj := by
    intro u v a b h
    rcases h with ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  bad_mem_left := by
    intro u v a b h
    rcases h with ⟨_, _, ha, _⟩ | ⟨_, _, _, ha⟩
    · exact Finset.mem_range.mpr ha
    · rw [ha]
      exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
  bad_right_unique := by
    intro u v a b₁ b₂ h₁ h₂
    rcases h₁ with ⟨hu₁, _, _, hb₁⟩ | ⟨hu₁, _, hb₁_lt, ha₁⟩ <;>
    rcases h₂ with ⟨hu₂, _, _, hb₂⟩ | ⟨hu₂, _, hb₂_lt, ha₂⟩
    · exact hb₁.trans hb₂.symm
    · omega
    · omega
    · have hmod : (b₁ + 1) % (2 * Δ) = (b₂ + 1) % (2 * Δ) := ha₁.symm.trans ha₂
      by_cases h1 : b₁ + 1 < 2 * Δ <;> by_cases h2 : b₂ + 1 < 2 * Δ
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
        omega
      · have hb₂_eq : b₂ + 1 = 2 * Δ := by omega
        rw [Nat.mod_eq_of_lt h1, hb₂_eq, Nat.mod_self] at hmod
        omega
      · have hb₁_eq : b₁ + 1 = 2 * Δ := by omega
        rw [hb₁_eq, Nat.mod_self, Nat.mod_eq_of_lt h2] at hmod
        omega
      · omega

lemma kkx_example5 (Δ : ℕ) (hΔ : 1 ≤ Δ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.maxDegree ≤ Δ ∧ ¬ EDPColorable G (2 * Δ) := by
  refine ⟨2 * Δ, kDeltaDelta Δ, inferInstance, kDeltaDelta_maxDegree_le Δ, ?_⟩
  intro hed
  obtain ⟨f, hf_eq⟩ := hed (kkxCover Δ hΔ)
  have hcard : Fintype.card (Fin (2 * Δ)) = 2 * Δ := Fintype.card_fin (2 * Δ)
  have hf_inj_col : (kkxCover Δ hΔ).IsInjectiveColoring f :=
    ((kkxCover Δ hΔ).isEquitableColoring_iff_injective_of_le f
      (by rw [hcard]; omega) (by rw [hcard])).mp hf_eq
  rcases hf_inj_col with ⟨hf_col, hf_inj⟩
  -- `f` is a bijection from `Fin (2 * Δ)` onto `Finset.range (2 * Δ)`
  have himg_sub : (Finset.univ : Finset (Fin (2 * Δ))).image f ⊆ Finset.range (2 * Δ) := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨v, _, rfl⟩
    exact hf_col.1 v
  have himg_eq : (Finset.univ : Finset (Fin (2 * Δ))).image f = Finset.range (2 * Δ) := by
    apply Finset.eq_of_subset_of_card_le himg_sub
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin,
      Finset.card_range]
  let leftV : Finset (Fin (2 * Δ)) := Finset.univ.filter (fun u : Fin (2 * Δ) => u.val < Δ)
  let L : Finset ℕ := leftV.image f
  -- `L` is closed under `a ↦ (a + 1) % (2 * Δ)`
  have hL_closed : ∀ a ∈ L, (a + 1) % (2 * Δ) ∈ L := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨u, huL, rfl⟩
    have hu_lt : u.val < Δ := (Finset.mem_filter.mp huL).2
    have hfu_lt : f u < 2 * Δ := Finset.mem_range.mp (hf_col.1 u)
    let b : ℕ := (f u + 1) % (2 * Δ)
    have hb_mem : b ∈ (Finset.univ : Finset (Fin (2 * Δ))).image f := by
      rw [himg_eq]
      exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
    rcases Finset.mem_image.mp hb_mem with ⟨v, _, hfv⟩
    have hv_lt : v.val < Δ := by
      by_contra hge
      have hv_ge : Δ ≤ v.val := by omega
      have hadj : (kDeltaDelta Δ).Adj u v := Or.inl ⟨hu_lt, hv_ge⟩
      have hbad : (kkxCover Δ hΔ).bad u v (f u) (f v) :=
        Or.inl ⟨hu_lt, hv_ge, hfu_lt, hfv⟩
      exact hf_col.2 u v hadj hbad
    have hvL : v ∈ leftV := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_lt⟩
    exact Finset.mem_image.mpr ⟨v, hvL, hfv⟩
  -- Pick `u₀ = ⟨0, _⟩ ∈ leftV`, so `a₀ = f u₀ ∈ L`
  let u₀ : Fin (2 * Δ) := ⟨0, by omega⟩
  have hu₀ : u₀ ∈ leftV := Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, by dsimp [u₀]; omega⟩
  let a₀ : ℕ := f u₀
  have ha₀_mem : a₀ ∈ L := Finset.mem_image.mpr ⟨u₀, hu₀, rfl⟩
  have ha₀_lt : a₀ < 2 * Δ := Finset.mem_range.mp (hf_col.1 u₀)
  -- By induction on `t`, `(a₀ + t) % (2 * Δ) ∈ L` for all `t`
  have hshift : ∀ t : ℕ, (a₀ + t) % (2 * Δ) ∈ L := by
    intro t
    induction t with
    | zero =>
      simpa [Nat.mod_eq_of_lt ha₀_lt] using ha₀_mem
    | succ t iht =>
      have hstep := hL_closed _ iht
      have hmod_eq : ((a₀ + t) % (2 * Δ) + 1) % (2 * Δ) = (a₀ + (t + 1)) % (2 * Δ) := by
        rw [← Nat.add_assoc, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rwa [hmod_eq] at hstep
  -- Therefore `Finset.range (2 * Δ) ⊆ L`
  have hrange_sub : Finset.range (2 * Δ) ⊆ L := by
    intro c hc
    have hc_lt : c < 2 * Δ := Finset.mem_range.mp hc
    have hmem := hshift (c + 2 * Δ - a₀)
    have heq : (a₀ + (c + 2 * Δ - a₀)) % (2 * Δ) = c := by
      have h1 : a₀ + (c + 2 * Δ - a₀) = c + 2 * Δ := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hc_lt]
    rwa [heq] at hmem
  have hL_ge : 2 * Δ ≤ L.card := by
    rw [← Finset.card_range (2 * Δ)]
    exact Finset.card_le_card hrange_sub
  -- On the other hand `L.card ≤ leftV.card ≤ Δ`
  have hleftV_le : leftV.card ≤ Δ := by
    have hinj : Set.InjOn (fun u : Fin (2 * Δ) => u.val) (leftV : Set (Fin (2 * Δ))) :=
      fun _ _ _ _ h => Fin.ext h
    have hsub : leftV.image (fun u : Fin (2 * Δ) => u.val) ⊆ Finset.range Δ := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
    calc
      leftV.card = (leftV.image (fun u : Fin (2 * Δ) => u.val)).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range Δ).card := Finset.card_le_card hsub
      _ = Δ := Finset.card_range Δ
  have hL_le : L.card ≤ Δ := Finset.card_image_le.trans hleftV_le
  omega

end KKXExample5

section PaddingReductions

/-- Pad a simple graph `G` on `Fin n` with `N - n` isolated vertices to `Fin N`. -/
def padGraph {n N : ℕ} (_hnN : n ≤ N) (G : SimpleGraph (Fin n)) : SimpleGraph (Fin N) where
  Adj u v := if h : u.val < n ∧ v.val < n then G.Adj ⟨u.val, h.1⟩ ⟨v.val, h.2⟩ else False
  symm := ⟨fun u v h => by
    by_cases hu : u.val < n <;> by_cases hv : v.val < n
    · simp only [hu, hv, and_self, ↓reduceDIte] at h ⊢
      exact h.symm
    · simp [hu, hv] at h
    · simp [hu, hv] at h
    · simp [hu, hv] at h⟩
  loopless := ⟨fun u h => by
    by_cases hu : u.val < n
    · simp only [hu, and_self, ↓reduceDIte] at h
      exact G.ne_of_adj h rfl
    · simp [hu] at h⟩

instance instDecidableRelPadGraph {n N : ℕ} (hnN : n ≤ N)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    DecidableRel (padGraph hnN G).Adj := by
  intro u v
  unfold padGraph
  infer_instance

lemma padGraph_maxDegree_le {n N : ℕ} (hnN : n ≤ N)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (padGraph hnN G).maxDegree ≤ G.maxDegree := by
  refine SimpleGraph.maxDegree_le_of_forall_degree_le _ G.maxDegree (fun u => ?_)
  rw [SimpleGraph.degree]
  by_cases hu : u.val < n
  · have hdeg_le : ((padGraph hnN G).neighborFinset u).card ≤
        (G.neighborFinset ⟨u.val, hu⟩).card := by
      refine Finset.card_le_card_of_injOn
        (fun v : Fin N => if hv : v.val < n then (⟨v.val, hv⟩ : Fin n) else ⟨u.val, hu⟩) ?_ ?_
      · intro v hv
        have hadj : (padGraph hnN G).Adj u v :=
          (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_coe.mp hv)
        have hv_lt : v.val < n := by
          unfold padGraph at hadj
          by_cases h : v.val < n
          · exact h
          · simp [hu, h] at hadj
        dsimp only
        simp only [hv_lt, ↓reduceDIte, Finset.mem_coe, SimpleGraph.mem_neighborFinset]
        unfold padGraph at hadj
        simpa [hu, hv_lt] using hadj
      · intro v₁ hv₁ v₂ hv₂ heq
        dsimp only at heq
        have hadj₁ : (padGraph hnN G).Adj u v₁ :=
          (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_coe.mp hv₁)
        have hadj₂ : (padGraph hnN G).Adj u v₂ :=
          (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_coe.mp hv₂)
        have hv₁_lt : v₁.val < n := by
          unfold padGraph at hadj₁
          by_cases h : v₁.val < n
          · exact h
          · simp [hu, h] at hadj₁
        have hv₂_lt : v₂.val < n := by
          unfold padGraph at hadj₂
          by_cases h : v₂.val < n
          · exact h
          · simp [hu, h] at hadj₂
        simp only [hv₁_lt, hv₂_lt, ↓reduceDIte] at heq
        exact Fin.ext (Fin.mk.inj heq)
    exact hdeg_le.trans (G.degree_le_maxDegree ⟨u.val, hu⟩)
  · have hempty : (padGraph hnN G).neighborFinset u = ∅ := by
      ext v
      simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
      unfold padGraph
      simp [hu]
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

/-- Pad a `k`-cover `H` of `G` on `Fin n` (`1 ≤ n ≤ N`) to `padGraph hnN G` on `Fin N`,
assigning `H.list ⟨0, hn⟩` to each added isolated vertex and empty matchings on incident pairs. -/
def padKCover {n N k : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N)
    {G : SimpleGraph (Fin n)} (H : KCover G ℕ k) :
    KCover (padGraph hnN G) ℕ k where
  list u := if hu : u.val < n then H.list ⟨u.val, hu⟩ else H.list ⟨0, hn⟩
  list_card u := by
    split_ifs <;> exact H.list_card _
  bad u v a b := if h : u.val < n ∧ v.val < n then H.bad ⟨u.val, h.1⟩ ⟨v.val, h.2⟩ a b else False
  bad_symm := by
    intro u v a b hbad
    by_cases hu : u.val < n <;> by_cases hv : v.val < n
    · simp only [hu, hv, and_self, ↓reduceDIte] at hbad ⊢
      exact H.bad_symm hbad
    · simp [hu, hv] at hbad
    · simp [hu, hv] at hbad
    · simp [hu, hv] at hbad
  bad_adj := by
    intro u v a b hbad
    unfold padGraph
    by_cases hu : u.val < n <;> by_cases hv : v.val < n
    · simp only [hu, hv, and_self, ↓reduceDIte] at hbad ⊢
      exact H.bad_adj hbad
    · simp [hu, hv] at hbad
    · simp [hu, hv] at hbad
    · simp [hu, hv] at hbad
  bad_mem_left := by
    intro u v a b hbad
    by_cases hu : u.val < n <;> by_cases hv : v.val < n
    · simp only [hu, hv, and_self, ↓reduceDIte] at hbad ⊢
      exact H.bad_mem_left hbad
    · simp [hu, hv] at hbad
    · simp [hu, hv] at hbad
    · simp [hu, hv] at hbad
  bad_right_unique := by
    intro u v a b₁ b₂ h₁ h₂
    by_cases hu : u.val < n <;> by_cases hv : v.val < n
    · simp only [hu, hv, and_self, ↓reduceDIte] at h₁ h₂
      exact H.bad_right_unique h₁ h₂
    · simp [hu, hv] at h₁
    · simp [hu, hv] at h₁
    · simp [hu, hv] at h₁

lemma restrict_padKCover_coloring {n N k : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N)
    {G : SimpleGraph (Fin n)} (H : KCover G ℕ k) {g : Fin N → ℕ}
    (hg : (padKCover hn hnN H).IsColoring g) :
    H.IsColoring (fun v : Fin n => g ⟨v.val, lt_of_lt_of_le v.isLt hnN⟩) := by
  refine ⟨fun v => ?_, fun u v huv hbad => ?_⟩
  · have hmem := hg.1 ⟨v.val, lt_of_lt_of_le v.isLt hnN⟩
    simpa [padKCover, v.isLt] using hmem
  · have hadj' : (padGraph hnN G).Adj ⟨u.val, lt_of_lt_of_le u.isLt hnN⟩
        ⟨v.val, lt_of_lt_of_le v.isLt hnN⟩ := by
      unfold padGraph
      simpa [u.isLt, v.isLt] using huv
    have hbad' : (padKCover hn hnN H).bad ⟨u.val, lt_of_lt_of_le u.isLt hnN⟩
        ⟨v.val, lt_of_lt_of_le v.isLt hnN⟩
        (g ⟨u.val, lt_of_lt_of_le u.isLt hnN⟩) (g ⟨v.val, lt_of_lt_of_le v.isLt hnN⟩) := by
      unfold padKCover
      simpa [u.isLt, v.isLt] using hbad
    exact hg.2 _ _ hadj' hbad'

lemma restrict_colorClass_card_le {n N : ℕ} (hnN : n ≤ N) (g : Fin N → ℕ) (c : ℕ) :
    (KCover.colorClass (fun v : Fin n => g ⟨v.val, lt_of_lt_of_le v.isLt hnN⟩) c).card ≤
      (KCover.colorClass g c).card := by
  refine Finset.card_le_card_of_injOn (fun v : Fin n => (⟨v.val, lt_of_lt_of_le v.isLt hnN⟩ : Fin N))
    ?_ ?_
  · intro v hv
    have hfv : g ⟨v.val, lt_of_lt_of_le v.isLt hnN⟩ = c := (Finset.mem_filter.mp hv).2
    simp [KCover.colorClass, hfv]
  · intro u _ v _ h
    dsimp only at h
    exact Fin.ext (Fin.mk.inj h)

lemma cap_mul_eq (m k : ℕ) (hk : 1 ≤ k) : cap (m * k) k = m := by
  unfold cap
  have hk_pos : 0 < k := by omega
  have hge : m ≤ (m * k + k - 1) / k :=
    (Nat.le_div_iff_mul_le hk_pos).mpr (by omega)
  have hlt : (m * k + k - 1) / k < m + 1 :=
    (Nat.div_lt_iff_lt_mul hk_pos).mpr (by rw [Nat.succ_mul]; omega)
  omega

/-- Padding `1 ≤ n ≤ k` up to `k` vertices preserves `maxDegree ≤ Δ` and yields SEDP. -/
lemma pad_to_k_sedp (Δ n k : ℕ) (hn : 1 ≤ n) (hnk : n ≤ k)
    (hfull : ∀ (G' : SimpleGraph (Fin k)) [DecidableRel G'.Adj],
      G'.maxDegree ≤ Δ → SEDPColorable G' k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hdeg : G.maxDegree ≤ Δ) :
    SEDPColorable G k := by
  intro H
  have hdeg' : (padGraph hnk G).maxDegree ≤ Δ := (padGraph_maxDegree_le hnk G).trans hdeg
  obtain ⟨g, hg⟩ := hfull (padGraph hnk G) hdeg' (padKCover hn hnk H)
  let f : Fin n → ℕ := fun v => g ⟨v.val, lt_of_lt_of_le v.isLt hnk⟩
  have hcap_n : cap n k = 1 := cap_eq_one_of_le hn hnk
  have hcap_k : cap k k = 1 := cap_eq_one_of_le (le_trans hn hnk) le_rfl
  refine ⟨f, ⟨restrict_padKCover_coloring hn hnk H hg.1.1, fun c => ?_⟩, ?_⟩
  · rw [Fintype.card_fin, hcap_n, ← hcap_k]
    have hg_c := hg.1.2 c
    rw [Fintype.card_fin] at hg_c
    exact (restrict_colorClass_card_le hnk g c).trans hg_c
  · rw [Fintype.card_fin]
    have hrem : rem n k = n := by
      unfold rem
      rw [hcap_n]
      simp
    rw [hrem]
    calc
      (KCover.fullColors k f).card
        ≤ (Finset.univ.image f).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := by simp

/-- Padding `n` up to `N = cap n k * k` reduces EDP on `Fin n` to SEDP on `Fin N`. -/
lemma pad_to_N_edp (Δ n k : ℕ) (hk : 1 ≤ k)
    (hfull : ∀ (G' : SimpleGraph (Fin (cap n k * k))) [DecidableRel G'.Adj],
      G'.maxDegree ≤ Δ → SEDPColorable G' k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hdeg : G.maxDegree ≤ Δ) :
    EDPColorable G k := by
  intro H
  by_cases hn : n = 0
  · subst hn
    refine ⟨Fin.elim0, ⟨fun v => Fin.elim0 v, fun u _ _ => Fin.elim0 u⟩, fun c => ?_⟩
    simp [KCover.colorClass]
  · have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn
    have hnN : n ≤ cap n k * k := cap_mul_ge (by omega)
    have hdeg' : (padGraph hnN G).maxDegree ≤ Δ := (padGraph_maxDegree_le hnN G).trans hdeg
    obtain ⟨g, hg⟩ := hfull (padGraph hnN G) hdeg' (padKCover hn_pos hnN H)
    let f : Fin n → ℕ := fun v => g ⟨v.val, lt_of_lt_of_le v.isLt hnN⟩
    refine ⟨f, restrict_padKCover_coloring hn_pos hnN H hg.1.1, fun c => ?_⟩
    have hg_c := hg.1.2 c
    rw [Fintype.card_fin, cap_mul_eq (cap n k) k hk] at hg_c
    rw [Fintype.card_fin]
    exact (restrict_colorClass_card_le hnN g c).trans hg_c

end PaddingReductions

/-- Proof of the auxiliary reductions contract (`LinearDP.Contracts.AuxReductionsContract`). -/
theorem foundations_aux_reductions : LinearDP.Contracts.AuxReductionsContract :=
  ⟨edgeless_sedp, kkx_example5, pad_to_k_sedp, pad_to_N_edp⟩

end LinearDP.Foundations
