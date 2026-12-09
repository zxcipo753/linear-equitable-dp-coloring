module

public import LinearDP.SpecGate
public import LinearDP.Contracts

@[expose] public section

/-!
# Maximum Degree One, `k ≥ 3`, Arbitrary `k`-Covers (Section 6)

Proves the degree-one half of Theorem 2: every finite simple graph with
`maxDegree ≤ 1` is SEDP `k`-colorable for every `k ≥ 3`.
-/

namespace LinearDP.PlainAndDegOne.DegOne

open LinearDP.SpecGate
open LinearDP.Contracts

/-! ## Arithmetic helpers for removing a full `k`-block -/

lemma cap_add_k {n' k : ℕ} (hk : 0 < k) :
    cap (n' + k) k = cap n' k + 1 := by
  unfold cap
  have h : n' + k + k - 1 = (n' + k - 1) + k := by omega
  rw [h, Nat.add_div_right _ hk]

lemma rem_add_k {n' k : ℕ} (hn' : 0 < n') (hk : 0 < k) :
    rem (n' + k) k = rem n' k := by
  unfold rem
  rw [cap_add_k hk]
  have hpos : 1 ≤ cap n' k := cap_pos hn' hk
  have hmul : cap n' k * k = (cap n' k - 1) * k + k := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  simp only [Nat.add_sub_cancel]
  rw [hmul]
  omega

lemma cap_self {k : ℕ} (hk : 0 < k) : cap k k = 1 :=
  cap_eq_one_of_le hk (le_refl k)

lemma rem_self {k : ℕ} (hk : 0 < k) : rem k k = k := by
  unfold rem
  rw [cap_self hk]
  simp

/-! ## Structural lemmas for `maxDegree ≤ 1` and the 3-vertex finish -/

lemma adj_unique_of_maxDegree_le_one {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hdeg : G.maxDegree ≤ 1) {u v w : Fin n} (huv : G.Adj u v) (huw : G.Adj u w) :
    v = w := by
  have hcard : (G.neighborFinset u).card ≤ 1 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact (G.degree_le_maxDegree u).trans hdeg
  exact Finset.card_le_one.mp hcard
    v ((SimpleGraph.mem_neighborFinset G u v).mpr huv)
    w ((SimpleGraph.mem_neighborFinset G u w).mpr huw)

lemma forb_card_le_one {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hdeg : G.maxDegree ≤ 1) (H : KCover G ℕ k) (a : Fin n)
    (P : Fin n → Prop) (g : Fin n → ℕ)
    [DecidablePred (fun c : ℕ => ∃ y : Fin n, P y ∧ G.Adj a y ∧ H.bad a y c (g y))] :
    ((H.list a).filter (fun c => ∃ y : Fin n, P y ∧ G.Adj a y ∧ H.bad a y c (g y))).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro c₁ hc₁ c₂ hc₂
  rcases (Finset.mem_filter.mp hc₁).2 with ⟨y₁, _, hadj₁, hbad₁⟩
  rcases (Finset.mem_filter.mp hc₂).2 with ⟨y₂, _, hadj₂, hbad₂⟩
  have hy : y₁ = y₂ := adj_unique_of_maxDegree_le_one hdeg hadj₁ hadj₂
  subst hy
  exact H.bad_left_unique hbad₁ hbad₂

/-- If two lists `A, B` of size `≥ 2` have no distinct compatible pair under a
partial matching `bad`, then `|A| = 2` and `bad x y` holds for all distinct `x, y ∈ A`. -/
lemma no_pair_forces_eq_pair {A B : Finset ℕ} {bad : ℕ → ℕ → Prop}
    (hA : 2 ≤ A.card) (hB : 2 ≤ B.card)
    (h_right : ∀ a b₁ b₂, bad a b₁ → bad a b₂ → b₁ = b₂)
    (hfail : ∀ a ∈ A, ∀ b ∈ B, a = b ∨ bad a b) :
    A.card = 2 ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → bad x y := by
  have hsub_and_card : ∀ a ∈ A, a ∈ B ∧ B.card = 2 := by
    intro a ha
    have herase_le : (B.erase a).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro b₁ hb₁ b₂ hb₂
      have hne₁ : b₁ ≠ a := (Finset.mem_erase.mp hb₁).1
      have hne₂ : b₂ ≠ a := (Finset.mem_erase.mp hb₂).1
      have hbad₁ : bad a b₁ :=
        (hfail a ha b₁ (Finset.mem_erase.mp hb₁).2).resolve_left (Ne.symm hne₁)
      have hbad₂ : bad a b₂ :=
        (hfail a ha b₂ (Finset.mem_erase.mp hb₂).2).resolve_left (Ne.symm hne₂)
      exact h_right a b₁ b₂ hbad₁ hbad₂
    have haB : a ∈ B := by
      by_contra hnot
      rw [Finset.erase_eq_of_notMem hnot] at herase_le
      omega
    have hBcard : B.card = 2 := by
      have h1 := Finset.card_erase_add_one haB
      omega
    exact ⟨haB, hBcard⟩
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  have hB2 : B.card = 2 := (hsub_and_card a₀ ha₀).2
  have hAB : A ⊆ B := fun a ha => (hsub_and_card a ha).1
  have hAeqB : A = B := Finset.eq_of_subset_of_card_le hAB (by omega)
  refine ⟨by rw [hAeqB, hB2], ?_⟩
  intro x hx y hy hxy
  have hyB : y ∈ B := hAeqB ▸ hy
  exact (hfail x hx y hyB).resolve_left hxy

/-- Given available lists `|Lu| ≥ 3`, `|Lv| ≥ 3`, `|Lw| ≥ 2` and a partial matching
`bad` on the edge `uv`, there exist pairwise distinct `cw ∈ Lw`, `cu ∈ Lu`, `cv ∈ Lv`
avoiding `bad cu cv`. -/
lemma exists_compatible_triple {Lu Lv Lw : Finset ℕ} {bad : ℕ → ℕ → Prop}
    (hLu : 3 ≤ Lu.card) (hLv : 3 ≤ Lv.card) (hLw : 2 ≤ Lw.card)
    (h_right : ∀ a b₁ b₂, bad a b₁ → bad a b₂ → b₁ = b₂) :
    ∃ cw ∈ Lw, ∃ cu ∈ Lu, ∃ cv ∈ Lv, cu ≠ cw ∧ cv ≠ cw ∧ cu ≠ cv ∧ ¬ bad cu cv := by
  by_contra hnone
  have hfail_all : ∀ cw ∈ Lw, ∀ cu ∈ Lu.erase cw, ∀ cv ∈ Lv.erase cw,
      cu = cv ∨ bad cu cv := by
    intro cw hcw cu hcu cv hcv
    by_contra hnot
    push Not at hnot
    apply hnone
    exact ⟨cw, hcw, cu, (Finset.mem_erase.mp hcu).2, cv, (Finset.mem_erase.mp hcv).2,
      (Finset.mem_erase.mp hcu).1, (Finset.mem_erase.mp hcv).1, hnot.1, hnot.2⟩
  obtain ⟨t₁, ht₁, t₂, ht₂, htne⟩ := Finset.one_lt_card.mp (by omega : 1 < Lw.card)
  have hA₁_ge : 2 ≤ (Lu.erase t₁).card := by
    have := Finset.pred_card_le_card_erase (s := Lu) (a := t₁)
    omega
  have hB₁_ge : 2 ≤ (Lv.erase t₁).card := by
    have := Finset.pred_card_le_card_erase (s := Lv) (a := t₁)
    omega
  have hA₂_ge : 2 ≤ (Lu.erase t₂).card := by
    have := Finset.pred_card_le_card_erase (s := Lu) (a := t₂)
    omega
  have hB₂_ge : 2 ≤ (Lv.erase t₂).card := by
    have := Finset.pred_card_le_card_erase (s := Lv) (a := t₂)
    omega
  obtain ⟨hA₁_card, hA₁_bad⟩ :=
    no_pair_forces_eq_pair hA₁_ge hB₁_ge h_right (hfail_all t₁ ht₁)
  obtain ⟨hA₂_card, hA₂_bad⟩ :=
    no_pair_forces_eq_pair hA₂_ge hB₂_ge h_right (hfail_all t₂ ht₂)
  have ht₁_mem : t₁ ∈ Lu := by
    by_contra hnot
    rw [Finset.erase_eq_of_notMem hnot] at hA₁_card
    omega
  have hLu3 : Lu.card = 3 := by
    have := Finset.card_erase_add_one ht₁_mem
    omega
  have ht₂_mem : t₂ ∈ Lu := by
    by_contra hnot
    rw [Finset.erase_eq_of_notMem hnot] at hA₂_card
    omega
  have ht₂_in_A₁ : t₂ ∈ Lu.erase t₁ := Finset.mem_erase.mpr ⟨htne.symm, ht₂_mem⟩
  have hrem_pos : 0 < ((Lu.erase t₁).erase t₂).card := by
    have := Finset.card_erase_add_one ht₂_in_A₁
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hrem_pos
  have hz_ne2 : z ≠ t₂ := (Finset.mem_erase.mp hz).1
  have hz_A₁ : z ∈ Lu.erase t₁ := (Finset.mem_erase.mp hz).2
  have hz_ne1 : z ≠ t₁ := (Finset.mem_erase.mp hz_A₁).1
  have hz_Lu : z ∈ Lu := (Finset.mem_erase.mp hz_A₁).2
  have hz_A₂ : z ∈ Lu.erase t₂ := Finset.mem_erase.mpr ⟨hz_ne2, hz_Lu⟩
  have ht₁_A₂ : t₁ ∈ Lu.erase t₂ := Finset.mem_erase.mpr ⟨htne, ht₁_mem⟩
  have hbad2 : bad z t₂ := hA₁_bad z hz_A₁ t₂ ht₂_in_A₁ hz_ne2
  have hbad1 : bad z t₁ := hA₂_bad z hz_A₂ t₁ ht₁_A₂ hz_ne1
  exact htne (h_right z t₁ t₂ hbad1 hbad2)

/-! ## Core extension lemma on a `k`-set containing an edge `u ~ v` -/

lemma extend_on_k_set_deg_one {n k : ℕ} (hk : 3 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hdeg : G.maxDegree ≤ 1)
    (H : KCover G ℕ k)
    (X : Finset (Fin n)) (hXcard : X.card = k)
    (u v : Fin n) (huX : u ∈ X) (hvX : v ∈ X) (huv : G.Adj u v)
    (f_ext : {x : Fin n // x ∉ X} → ℕ) :
    ∃ g : Fin n → ℕ,
      (∀ (x : Fin n) (hx : x ∉ X), g x = f_ext ⟨x, hx⟩) ∧
      (∀ x ∈ X, g x ∈ H.list x) ∧
      Set.InjOn g (X : Set (Fin n)) ∧
      (∀ x ∈ X, ∀ y : Fin n, G.Adj x y → ¬ H.bad x y (g x) (g y)) := by
  classical
  have huv_ne : u ≠ v := G.ne_of_adj huv
  have hpair_sub : ({u, v} : Finset (Fin n)) ⊆ X := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hpair_card : ({u, v} : Finset (Fin n)).card = 2 := Finset.card_pair huv_ne
  have hrem_ne : (X \ {u, v}).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hpair_sub, hXcard, hpair_card]
    omega
  obtain ⟨w, hw_sdiff⟩ := hrem_ne
  have hwX : w ∈ X := (Finset.mem_sdiff.mp hw_sdiff).1
  have hwu : w ≠ u := by
    intro h; subst h
    exact (Finset.mem_sdiff.mp hw_sdiff).2 (by simp)
  have hwv : w ≠ v := by
    intro h; subst h
    exact (Finset.mem_sdiff.mp hw_sdiff).2 (by simp)
  let T : Finset (Fin n) := {u, v, w}
  have hTsub : T ⊆ X := by
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hTcard : T.card = 3 := by
    dsimp [T]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hwv.symm]
    · simp [huv_ne, hwu.symm]
  let R : Finset (Fin n) := X \ T
  have hRcard : R.card = k - 3 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTsub, hXcard, hTcard]
  -- Step 1: greedily color any subset `S ⊆ R`
  have hgreedy : ∀ S : Finset (Fin n), S ⊆ R →
      ∃ g : Fin n → ℕ,
        (∀ (x : Fin n) (hx : x ∉ X), g x = f_ext ⟨x, hx⟩) ∧
        (∀ x ∈ S, g x ∈ H.list x) ∧
        Set.InjOn g (S : Set (Fin n)) ∧
        (∀ x ∈ S, ∀ y : Fin n, (y ∈ S ∨ y ∉ X) → G.Adj x y → ¬ H.bad x y (g x) (g y)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨fun x => if hx : x ∉ X then f_ext ⟨x, hx⟩ else 0, ?_, ?_, ?_, ?_⟩
      · intro x hx; simp [hx]
      · intro x hx; exact (Finset.notMem_empty x hx).elim
      · intro x hx; exact (Finset.notMem_empty x hx).elim
      · intro x hx; exact (Finset.notMem_empty x hx).elim
    | @insert a S haS ih =>
      intro hsub
      have hSR : S ⊆ R := (Finset.subset_insert a S).trans hsub
      have haR : a ∈ R := hsub (Finset.mem_insert_self a S)
      have haX : a ∈ X := (Finset.mem_sdiff.mp haR).1
      obtain ⟨g, hg_ext, hg_mem, hg_inj, hg_bad⟩ := ih hSR
      let Forb : Finset ℕ :=
        (H.list a).filter (fun c => ∃ y : Fin n, (y ∈ S ∨ y ∉ X) ∧ G.Adj a y ∧ H.bad a y c (g y))
      have hForb_le : Forb.card ≤ 1 :=
        forb_card_le_one hdeg H a (fun y => y ∈ S ∨ y ∉ X) g
      have hScard_lt : S.card < R.card := by
        have hlt : S.card + 1 ≤ R.card := by
          rw [← Finset.card_insert_of_notMem haS]
          exact Finset.card_le_card hsub
        omega
      have hbad_union_lt : (S.image g ∪ Forb).card < (H.list a).card := by
        have h1 : (S.image g ∪ Forb).card ≤ (S.image g).card + Forb.card :=
          Finset.card_union_le _ _
        have h2 : (S.image g).card ≤ S.card := Finset.card_image_le
        rw [H.list_card a]
        omega
      have hrem_pos : 0 < (H.list a \ (S.image g ∪ Forb)).card := by
        have := Finset.le_card_sdiff (S.image g ∪ Forb) (H.list a)
        omega
      obtain ⟨c, hc⟩ := Finset.card_pos.mp hrem_pos
      have hc_list : c ∈ H.list a := (Finset.mem_sdiff.mp hc).1
      have hc_not_union : c ∉ S.image g ∪ Forb := (Finset.mem_sdiff.mp hc).2
      have hc_not_img : c ∉ S.image g := fun h => hc_not_union (Finset.mem_union_left _ h)
      have hc_not_forb : c ∉ Forb := fun h => hc_not_union (Finset.mem_union_right _ h)
      let g' : Fin n → ℕ := Function.update g a c
      refine ⟨g', ?_, ?_, ?_, ?_⟩
      · intro x hx
        have hxa : x ≠ a := fun h => hx (h ▸ haX)
        simp only [g', Function.update_of_ne hxa]
        exact hg_ext x hx
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · simpa [g'] using hc_list
        · have hxa : x ≠ a := fun h => haS (h ▸ hxS)
          simp only [g', Function.update_of_ne hxa]
          exact hg_mem x hxS
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
        rcases hx with hxa | hxS <;> rcases hy with hya | hyS
        · exact hxa.trans hya.symm
        · have hyne : y ≠ a := fun h => haS (h ▸ hyS)
          simp only [g', hxa, Function.update_self, Function.update_of_ne hyne] at hxy
          exact (hc_not_img (Finset.mem_image.mpr ⟨y, hyS, hxy.symm⟩)).elim
        · have hxne : x ≠ a := fun h => haS (h ▸ hxS)
          simp only [g', hya, Function.update_self, Function.update_of_ne hxne] at hxy
          exact (hc_not_img (Finset.mem_image.mpr ⟨x, hxS, hxy⟩)).elim
        · have hxne : x ≠ a := fun h => haS (h ▸ hxS)
          have hyne : y ≠ a := fun h => haS (h ▸ hyS)
          simp only [g', Function.update_of_ne hxne, Function.update_of_ne hyne] at hxy
          exact hg_inj hxS hyS hxy
      · intro x hx y hy hadj hbad
        rcases Finset.mem_insert.mp hx with hxa | hxS
        · subst hxa
          have hyne : y ≠ x := (G.ne_of_adj hadj).symm
          have hy' : y ∈ S ∨ y ∉ X := by
            rcases hy with hyIns | hyNotX
            · exact Or.inl ((Finset.mem_insert.mp hyIns).resolve_left hyne)
            · exact Or.inr hyNotX
          simp only [g', Function.update_self, Function.update_of_ne hyne] at hbad
          exact hc_not_forb (Finset.mem_filter.mpr ⟨hc_list, y, hy', hadj, hbad⟩)
        · have hxne : x ≠ a := fun h => haS (h ▸ hxS)
          by_cases hya : y = a
          · subst hya
            simp only [g', Function.update_of_ne hxne, Function.update_self] at hbad
            exact hc_not_forb (Finset.mem_filter.mpr ⟨hc_list, x, Or.inl hxS, hadj.symm, H.bad_symm hbad⟩)
          · have hy' : y ∈ S ∨ y ∉ X := by
              rcases hy with hyIns | hyNotX
              · exact Or.inl ((Finset.mem_insert.mp hyIns).resolve_left hya)
              · exact Or.inr hyNotX
            simp only [g', Function.update_of_ne hxne, Function.update_of_ne hya] at hbad
            exact hg_bad x hxS y hy' hadj hbad
  -- Step 2: finish `{u, v, w}` using `exists_compatible_triple`
  obtain ⟨g, hg_ext, hg_mem, hg_inj, hg_bad⟩ := hgreedy R (Finset.Subset.refl R)
  let Used : Finset ℕ := R.image g
  have hUsed_le : Used.card ≤ k - 3 := by
    have : Used.card ≤ R.card := Finset.card_image_le
    omega
  let Lu : Finset ℕ := H.list u \ Used
  let Lv : Finset ℕ := H.list v \ Used
  let ForbW : Finset ℕ :=
    (H.list w).filter (fun c => ∃ y : Fin n, (y ∈ R ∨ y ∉ X) ∧ G.Adj w y ∧ H.bad w y c (g y))
  have hForbW_le : ForbW.card ≤ 1 := forb_card_le_one hdeg H w (fun y => y ∈ R ∨ y ∉ X) g
  let Lw : Finset ℕ := (H.list w \ Used) \ ForbW
  have hLu_ge : 3 ≤ Lu.card := by
    have h1 := Finset.le_card_sdiff Used (H.list u)
    rw [H.list_card u] at h1
    dsimp only [Lu]
    omega
  have hLv_ge : 3 ≤ Lv.card := by
    have h1 := Finset.le_card_sdiff Used (H.list v)
    rw [H.list_card v] at h1
    dsimp only [Lv]
    omega
  have hLw_ge : 2 ≤ Lw.card := by
    have h1 := Finset.le_card_sdiff Used (H.list w)
    have h2 := Finset.le_card_sdiff ForbW (H.list w \ Used)
    rw [H.list_card w] at h1
    dsimp only [Lw]
    omega
  obtain ⟨cw, hcw, cu, hcu, cv, hcv, hcu_ne_cw, hcv_ne_cw, hcu_ne_cv, hnot_bad_uv⟩ :=
    exists_compatible_triple (bad := H.bad u v) hLu_ge hLv_ge hLw_ge
      (fun a b₁ b₂ h₁ h₂ => H.bad_right_unique h₁ h₂)
  have hcu_list : cu ∈ H.list u := (Finset.mem_sdiff.mp hcu).1
  have hcu_not_used : cu ∉ Used := (Finset.mem_sdiff.mp hcu).2
  have hcv_list : cv ∈ H.list v := (Finset.mem_sdiff.mp hcv).1
  have hcv_not_used : cv ∉ Used := (Finset.mem_sdiff.mp hcv).2
  have hcw_sub : cw ∈ H.list w \ Used := (Finset.mem_sdiff.mp hcw).1
  have hcw_not_forb : cw ∉ ForbW := (Finset.mem_sdiff.mp hcw).2
  have hcw_list : cw ∈ H.list w := (Finset.mem_sdiff.mp hcw_sub).1
  have hcw_not_used : cw ∉ Used := (Finset.mem_sdiff.mp hcw_sub).2
  let gFinal : Fin n → ℕ :=
    Function.update (Function.update (Function.update g u cu) v cv) w cw
  have hgF_w : gFinal w = cw := by simp [gFinal]
  have hgF_v : gFinal v = cv := by simp [gFinal, hwv.symm]
  have hgF_u : gFinal u = cu := by simp [gFinal, hwu.symm, huv_ne]
  have hgF_other : ∀ x : Fin n, x ≠ u → x ≠ v → x ≠ w → gFinal x = g x := by
    intro x hxu hxv hxw
    simp [gFinal, hxu, hxv, hxw]
  have hX_split : ∀ x ∈ X, x = u ∨ x = v ∨ x = w ∨ x ∈ R := by
    intro x hx
    by_cases hxu : x = u
    · exact Or.inl hxu
    · by_cases hxv : x = v
      · exact Or.inr (Or.inl hxv)
      · by_cases hxw : x = w
        · exact Or.inr (Or.inr (Or.inl hxw))
        · exact Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hx, by simp [T, hxu, hxv, hxw]⟩)))
  refine ⟨gFinal, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hxu : x ≠ u := fun h => hx (h ▸ huX)
    have hxv : x ≠ v := fun h => hx (h ▸ hvX)
    have hxw : x ≠ w := fun h => hx (h ▸ hwX)
    rw [hgF_other x hxu hxv hxw]
    exact hg_ext x hx
  · intro x hx
    rcases hX_split x hx with rfl | rfl | rfl | hxR
    · rw [hgF_u]; exact hcu_list
    · rw [hgF_v]; exact hcv_list
    · rw [hgF_w]; exact hcw_list
    · have hxT : x ∉ T := (Finset.mem_sdiff.mp hxR).2
      have hxu : x ≠ u := fun h => hxT (by simp [T, h])
      have hxv : x ≠ v := fun h => hxT (by simp [T, h])
      have hxw : x ≠ w := fun h => hxT (by simp [T, h])
      rw [hgF_other x hxu hxv hxw]
      exact hg_mem x hxR
  · intro x hx y hy hxy
    have hx' : x ∈ X := hx
    have hy' : y ∈ X := hy
    rcases hX_split x hx' with rfl | rfl | rfl | hxR <;>
      rcases hX_split y hy' with rfl | rfl | rfl | hyR
    · rfl
    · rw [hgF_u, hgF_v] at hxy; exact (hcu_ne_cv hxy).elim
    · rw [hgF_u, hgF_w] at hxy; exact (hcu_ne_cw hxy).elim
    · have hyT : y ∉ T := (Finset.mem_sdiff.mp hyR).2
      rw [hgF_u, hgF_other y (fun h => hyT (by simp [T, h]))
        (fun h => hyT (by simp [T, h])) (fun h => hyT (by simp [T, h]))] at hxy
      exact (hcu_not_used (Finset.mem_image.mpr ⟨y, hyR, hxy.symm⟩)).elim
    · rw [hgF_v, hgF_u] at hxy; exact (hcu_ne_cv hxy.symm).elim
    · rfl
    · rw [hgF_v, hgF_w] at hxy; exact (hcv_ne_cw hxy).elim
    · have hyT : y ∉ T := (Finset.mem_sdiff.mp hyR).2
      rw [hgF_v, hgF_other y (fun h => hyT (by simp [T, h]))
        (fun h => hyT (by simp [T, h])) (fun h => hyT (by simp [T, h]))] at hxy
      exact (hcv_not_used (Finset.mem_image.mpr ⟨y, hyR, hxy.symm⟩)).elim
    · rw [hgF_w, hgF_u] at hxy; exact (hcu_ne_cw hxy.symm).elim
    · rw [hgF_w, hgF_v] at hxy; exact (hcv_ne_cw hxy.symm).elim
    · rfl
    · have hyT : y ∉ T := (Finset.mem_sdiff.mp hyR).2
      rw [hgF_w, hgF_other y (fun h => hyT (by simp [T, h]))
        (fun h => hyT (by simp [T, h])) (fun h => hyT (by simp [T, h]))] at hxy
      exact (hcw_not_used (Finset.mem_image.mpr ⟨y, hyR, hxy.symm⟩)).elim
    · have hxT : x ∉ T := (Finset.mem_sdiff.mp hxR).2
      rw [hgF_u, hgF_other x (fun h => hxT (by simp [T, h]))
        (fun h => hxT (by simp [T, h])) (fun h => hxT (by simp [T, h]))] at hxy
      exact (hcu_not_used (Finset.mem_image.mpr ⟨x, hxR, hxy⟩)).elim
    · have hxT : x ∉ T := (Finset.mem_sdiff.mp hxR).2
      rw [hgF_v, hgF_other x (fun h => hxT (by simp [T, h]))
        (fun h => hxT (by simp [T, h])) (fun h => hxT (by simp [T, h]))] at hxy
      exact (hcv_not_used (Finset.mem_image.mpr ⟨x, hxR, hxy⟩)).elim
    · have hxT : x ∉ T := (Finset.mem_sdiff.mp hxR).2
      rw [hgF_w, hgF_other x (fun h => hxT (by simp [T, h]))
        (fun h => hxT (by simp [T, h])) (fun h => hxT (by simp [T, h]))] at hxy
      exact (hcw_not_used (Finset.mem_image.mpr ⟨x, hxR, hxy⟩)).elim
    · have hxT : x ∉ T := (Finset.mem_sdiff.mp hxR).2
      have hyT : y ∉ T := (Finset.mem_sdiff.mp hyR).2
      rw [hgF_other x (fun h => hxT (by simp [T, h]))
          (fun h => hxT (by simp [T, h])) (fun h => hxT (by simp [T, h])),
        hgF_other y (fun h => hyT (by simp [T, h]))
          (fun h => hyT (by simp [T, h])) (fun h => hyT (by simp [T, h]))] at hxy
      exact hg_inj hxR hyR hxy
  · intro x hx y hadj hbad
    rcases hX_split x hx with hxu | hxv | hxw | hxR
    · subst hxu
      have hy : v = y := adj_unique_of_maxDegree_le_one hdeg huv hadj
      subst hy
      rw [hgF_u, hgF_v] at hbad
      exact hnot_bad_uv hbad
    · subst hxv
      have hy : u = y := adj_unique_of_maxDegree_le_one hdeg huv.symm hadj
      subst hy
      rw [hgF_v, hgF_u] at hbad
      exact hnot_bad_uv (H.bad_symm hbad)
    · subst hxw
      have hyu : y ≠ u := by
        intro h; subst h
        exact hwv (adj_unique_of_maxDegree_le_one hdeg huv hadj.symm).symm
      have hyv : y ≠ v := by
        intro h; subst h
        exact hwu (adj_unique_of_maxDegree_le_one hdeg huv.symm hadj.symm).symm
      have hyw : y ≠ x := (G.ne_of_adj hadj).symm
      have hy_or : y ∈ R ∨ y ∉ X := by
        by_cases hyX : y ∈ X
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨hyX, by simp [T, hyu, hyv, hyw]⟩)
        · exact Or.inr hyX
      rw [hgF_w, hgF_other y hyu hyv hyw] at hbad
      exact hcw_not_forb (Finset.mem_filter.mpr ⟨hcw_list, y, hy_or, hadj, hbad⟩)
    · have hxT : x ∉ T := (Finset.mem_sdiff.mp hxR).2
      have hxu : x ≠ u := fun h => hxT (by simp [T, h])
      have hxv : x ≠ v := fun h => hxT (by simp [T, h])
      have hxw : x ≠ w := fun h => hxT (by simp [T, h])
      have hyu : y ≠ u := by
        intro h; subst h
        exact hxv (adj_unique_of_maxDegree_le_one hdeg huv hadj.symm).symm
      have hyv : y ≠ v := by
        intro h; subst h
        exact hxu (adj_unique_of_maxDegree_le_one hdeg huv.symm hadj.symm).symm
      by_cases hyw : y = w
      · subst hyw
        rw [hgF_other x hxu hxv hxw, hgF_w] at hbad
        exact hcw_not_forb (Finset.mem_filter.mpr ⟨hcw_list, x, Or.inl hxR, hadj.symm, H.bad_symm hbad⟩)
      · have hy_or : y ∈ R ∨ y ∉ X := by
          by_cases hyX : y ∈ X
          · exact Or.inl (Finset.mem_sdiff.mpr ⟨hyX, by simp [T, hyu, hyv, hyw]⟩)
          · exact Or.inr hyX
        rw [hgF_other x hxu hxv hxw, hgF_other y hyu hyv hyw] at hbad
        exact hg_bad x hxR y hy_or hadj hbad

/-! ## Edgeless helper and `n = k` base case -/

lemma sedp_of_no_edges (hAux : AuxReductionsContract) {n k : ℕ} (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) (hno : ∀ u v : Fin n, ¬ G.Adj u v) :
    SEDPColorable G k := by
  intro H
  let Hbot : KCover (⊥ : SimpleGraph (Fin n)) ℕ k :=
    { list := H.list
      list_card := H.list_card
      bad := fun _ _ _ _ => False
      bad_symm := fun h => h.elim
      bad_adj := fun h => h.elim
      bad_mem_left := fun h => h.elim
      bad_right_unique := fun h => h.elim }
  obtain ⟨f, ⟨⟨hmem, _⟩, heq⟩, hfull⟩ := hAux.1 n k hk Hbot
  refine ⟨f, ⟨⟨hmem, fun u v huv _ => (hno u v huv).elim⟩, heq⟩, hfull⟩

lemma deg_one_sedp_eq_k (hAux : AuxReductionsContract) {k : ℕ} (hk : 3 ≤ k)
    (G : SimpleGraph (Fin k)) [DecidableRel G.Adj] (hdeg : G.maxDegree ≤ 1) :
    SEDPColorable G k := by
  classical
  by_cases hedge : ∃ u v : Fin k, G.Adj u v
  · rcases hedge with ⟨u, v, huv⟩
    intro H
    obtain ⟨g, _, hg_mem, hg_inj, hg_bad⟩ :=
      extend_on_k_set_deg_one hk G hdeg H Finset.univ (by simp)
        u v (Finset.mem_univ u) (Finset.mem_univ v) huv
        (fun x => (x.2 (Finset.mem_univ x.1)).elim)
    have hkpos : 0 < k := by omega
    have hg_col : H.IsColoring g :=
      ⟨fun x => hg_mem x (Finset.mem_univ x),
       fun x y hxy => hg_bad x (Finset.mem_univ x) y hxy⟩
    have hg_inj_all : Function.Injective g :=
      fun x y hxy => hg_inj (Finset.mem_univ x) (Finset.mem_univ y) hxy
    have hg_eq : H.IsEquitableColoring g :=
      (H.isEquitableColoring_iff_injective_of_le g
        (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin])).mpr ⟨hg_col, hg_inj_all⟩
    refine ⟨g, hg_eq, ?_⟩
    rw [Fintype.card_fin, rem_self hkpos]
    have hsub : KCover.fullColors k g ⊆ Finset.univ.image g := Finset.filter_subset _ _
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  · push Not at hedge
    exact sedp_of_no_edges hAux (by omega) G hedge

/-! ## Main degree-one theorem by strong induction on `n` -/

theorem deg_one_sedp (hAux : AuxReductionsContract) (k : ℕ) (hk : 3 ≤ k) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.maxDegree ≤ 1 → SEDPColorable G k := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ hdeg
    classical
    by_cases hedge : ∃ u v : Fin n, G.Adj u v
    · rcases hedge with ⟨u, v, huv⟩
      have hn_pos : 1 ≤ n := by have := u.isLt; omega
      by_cases hnk : n ≤ k
      · exact hAux.2.2.1 1 n k hn_pos hnk
          (fun G' _ hdeg' => deg_one_sedp_eq_k hAux hk G' hdeg') G hdeg
      · -- `k < n`: pick a `k`-set `X` containing `{u, v}`, color `V \ X` by IH, extend on `X`
        have hklt : k < n := Nat.lt_of_not_ge hnk
        have huv_ne : u ≠ v := G.ne_of_adj huv
        have hpair_card : ({u, v} : Finset (Fin n)).card = 2 := Finset.card_pair huv_ne
        have hcompl_card : (Finset.univ \ ({u, v} : Finset (Fin n))).card = n - 2 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
            Finset.card_univ, Fintype.card_fin, hpair_card]
        obtain ⟨T, hTsub, hTcard⟩ :=
          Finset.exists_subset_card_eq (s := Finset.univ \ ({u, v} : Finset (Fin n))) (n := k - 2) (by omega)
        let X : Finset (Fin n) := {u, v} ∪ T
        have hdisj_pair_T : Disjoint ({u, v} : Finset (Fin n)) T :=
          Finset.disjoint_left.mpr (fun x hx hxT => (Finset.mem_sdiff.mp (hTsub hxT)).2 hx)
        have hXcard : X.card = k := by
          rw [Finset.card_union_of_disjoint hdisj_pair_T, hpair_card, hTcard]
          omega
        have huX : u ∈ X := Finset.mem_union_left T (by simp)
        have hvX : v ∈ X := Finset.mem_union_left T (by simp)
        -- Reindex `V \ X` to `Fin (n - k)`
        let n' : ℕ := n - k
        have hn'_pos : 0 < n' := by omega
        have hn'_lt : n' < n := by omega
        have hcard_ext : Fintype.card {x : Fin n // x ∉ X} = n' := by
          have hset : (Finset.univ.filter (fun x : Fin n => x ∉ X)).card = n' := by
            have heq : Finset.univ.filter (fun x : Fin n => x ∉ X) = Finset.univ \ X := by
              ext x; simp
            rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
              Finset.card_univ, Fintype.card_fin, hXcard]
          simpa [Fintype.card_subtype] using hset
        let eExt : {x : Fin n // x ∉ X} ≃ Fin n' := Fintype.equivFinOfCardEq hcard_ext
        let ι : Fin n' → Fin n := fun i => (eExt.symm i).1
        have hι_inj : Function.Injective ι := fun i j hij =>
          eExt.symm.injective (Subtype.ext hij)
        let Gext : SimpleGraph (Fin n') := G.comap ι
        have hGext_deg : Gext.maxDegree ≤ 1 := by
          refine Gext.maxDegree_le_of_forall_degree_le 1 fun i => ?_
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          have hle : (Gext.neighborFinset i).card ≤ (G.neighborFinset (ι i)).card :=
            Finset.card_le_card_of_injOn ι
              (fun j hj => (SimpleGraph.mem_neighborFinset G (ι i) (ι j)).mpr
                ((SimpleGraph.mem_neighborFinset Gext i j).mp hj))
              (fun a _ b _ hab => hι_inj hab)
          rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
          exact hle.trans ((G.degree_le_maxDegree (ι i)).trans hdeg)
        intro H
        let Hext : KCover Gext ℕ k :=
          { list := fun i => H.list (ι i)
            list_card := fun i => H.list_card (ι i)
            bad := fun i j a b => H.bad (ι i) (ι j) a b
            bad_symm := fun h => H.bad_symm h
            bad_adj := fun h => H.bad_adj h
            bad_mem_left := fun h => H.bad_mem_left h
            bad_right_unique := fun h₁ h₂ => H.bad_right_unique h₁ h₂ }
        obtain ⟨fExt, ⟨⟨hfExt_mem, hfExt_bad⟩, hfExt_eq⟩, hfExt_full⟩ :=
          ih n' hn'_lt Gext hGext_deg Hext
        obtain ⟨g, hg_ext, hg_mem, hg_inj, hg_bad⟩ :=
          extend_on_k_set_deg_one hk G hdeg H X hXcard u v huX hvX huv
            (fun x => fExt (eExt x))
        have hg_col : H.IsColoring g := by
          refine ⟨fun x => ?_, fun x y hxy => ?_⟩
          · by_cases hx : x ∈ X
            · exact hg_mem x hx
            · rw [hg_ext x hx]
              have hmem := hfExt_mem (eExt ⟨x, hx⟩)
              simpa [Hext, ι] using hmem
          · by_cases hx : x ∈ X
            · exact hg_bad x hx y hxy
            · by_cases hy : y ∈ X
              · intro hbad
                exact hg_bad y hy x hxy.symm (H.bad_symm hbad)
              · rw [hg_ext x hx, hg_ext y hy]
                have hadj' : Gext.Adj (eExt ⟨x, hx⟩) (eExt ⟨y, hy⟩) := by
                  simpa [Gext, ι] using hxy
                have hnb := hfExt_bad (eExt ⟨x, hx⟩) (eExt ⟨y, hy⟩) hadj'
                simpa [Hext, ι] using hnb
        -- Relate each color class of `g` to `fExt` + at most `1` vertex in `X`
        have hcls_bound : ∀ c : ℕ,
            (KCover.colorClass g c).card ≤ (KCover.colorClass fExt c).card + 1 := by
          intro c
          have hsplit : KCover.colorClass g c =
              (KCover.colorClass g c ∩ X) ∪ (KCover.colorClass g c \ X) := by
            ext x
            simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
            tauto
          have hdisj : Disjoint (KCover.colorClass g c ∩ X) (KCover.colorClass g c \ X) :=
            Finset.disjoint_left.mpr (fun x hx1 hx2 =>
              (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2)
          have hX_le : (KCover.colorClass g c ∩ X).card ≤ 1 := by
            refine Finset.card_le_one.mpr ?_
            intro x hx y hy
            have hgx : g x = c := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2
            have hgy : g y = c := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).1).2
            exact hg_inj (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2 (hgx.trans hgy.symm)
          have hExt_eq : (KCover.colorClass g c \ X).card = (KCover.colorClass fExt c).card := by
            refine Finset.card_bij
              (fun (x : Fin n) (hx : x ∈ KCover.colorClass g c \ X) =>
                eExt ⟨x, (Finset.mem_sdiff.mp hx).2⟩) ?_ ?_ ?_
            · intro x hx
              have hx_notX : x ∉ X := (Finset.mem_sdiff.mp hx).2
              have hgx : g x = c := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
              rw [hg_ext x hx_notX] at hgx
              simp [KCover.colorClass, hgx]
            · intro x hx y hy heq
              exact congrArg Subtype.val (eExt.injective heq)
            · intro i hi
              have hfi : fExt i = c := (Finset.mem_filter.mp hi).2
              refine ⟨ι i, ?_, by simp [ι]⟩
              have hnotX : ι i ∉ X := (eExt.symm i).2
              refine Finset.mem_sdiff.mpr ⟨?_, hnotX⟩
              simp only [KCover.colorClass, Finset.mem_filter, Finset.mem_univ, true_and]
              rw [hg_ext (ι i) hnotX]
              simpa [ι] using hfi
          rw [hsplit, Finset.card_union_of_disjoint hdisj, hExt_eq]
          omega
        have hkpos : 0 < k := by omega
        have hn_eq : n = n' + k := by omega
        have hcap_eq : cap n k = cap n' k + 1 := by rw [hn_eq, cap_add_k hkpos]
        have hrem_eq : rem n k = rem n' k := by rw [hn_eq, rem_add_k hn'_pos hkpos]
        have hg_eq : H.IsEquitableColoring g := by
          refine ⟨hg_col, fun c => ?_⟩
          rw [Fintype.card_fin, hcap_eq]
          have h1 := hcls_bound c
          have h2 : (KCover.colorClass fExt c).card ≤ cap n' k := by
            simpa [Fintype.card_fin] using hfExt_eq c
          omega
        have hfull_sub : KCover.fullColors k g ⊆ KCover.fullColors k fExt := by
          intro c hc
          have hcard_g : (KCover.colorClass g c).card = cap n' k + 1 := by
            have := (Finset.mem_filter.mp hc).2
            rwa [Fintype.card_fin, hcap_eq] at this
          have h1 := hcls_bound c
          have h2 : (KCover.colorClass fExt c).card ≤ cap n' k := by
            simpa [Fintype.card_fin] using hfExt_eq c
          have hcard_ext_c : (KCover.colorClass fExt c).card = cap (Fintype.card (Fin n')) k := by
            rw [Fintype.card_fin]
            omega
          exact (KCover.mem_fullColors_iff (by rw [Fintype.card_fin]; exact hn'_pos) hkpos fExt c).mpr
            hcard_ext_c
        refine ⟨g, hg_eq, ?_⟩
        rw [Fintype.card_fin, hrem_eq]
        have hfull_le : (KCover.fullColors k fExt).card ≤ rem n' k := by
          simpa [Fintype.card_fin] using hfExt_full
        exact (Finset.card_le_card hfull_sub).trans hfull_le
    · push Not at hedge
      exact sedp_of_no_edges hAux (by omega) G hedge

end LinearDP.PlainAndDegOne.DegOne
