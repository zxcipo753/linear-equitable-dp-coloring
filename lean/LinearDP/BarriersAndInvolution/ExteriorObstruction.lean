module

public import LinearDP.SpecGate
public import LinearDP.Contracts
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Exterior-Degree Obstruction Lemma (Section 7)

Given a `k`-subset `X` of vertices, if some `1 ≤ j ≤ k` has at least `k - j + 1`
vertices in `X` each having at least `j` neighbors outside `X`, then there exist a
plain `k`-cover `H` on `Fin k` and a balanced exterior coloring `f_ext` of `G - X`
that admits no `H`-coloring extension injective on `X`.
-/

namespace LinearDP.BarriersAndInvolution

open LinearDP.SpecGate

/-- The exterior neighbors of `x` outside `X`. -/
def extNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (x : V) : Finset V :=
  G.neighborFinset x \ X

/-- The exterior degree of `x` with respect to `X`. -/
def extDeg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (x : V) : ℕ :=
  (extNeighbors G X x).card

/-- Counting residues modulo `k` among `{0, ..., M - 1}`. -/
private lemma card_fin_mod_eq {M k : ℕ} (hk : 0 < k) (c : Fin k) :
    (Finset.univ.filter (fun i : Fin M => i.val % k = c.val)).card =
      if c.val < M % k then M / k + 1 else M / k := by
  let m : ℕ := if c.val < M % k then M / k + 1 else M / k
  have hdiv : (M / k) * k + M % k = M := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod M k
  have hlt_M : ∀ t : Fin m, t.val * k + c.val < M := by
    intro t
    have ht : t.val < m := t.isLt
    by_cases hcr : c.val < M % k
    · have ht' : t.val ≤ M / k := by
        simp only [m, hcr, ↓reduceIte] at ht
        omega
      have hmul : t.val * k ≤ (M / k) * k := Nat.mul_le_mul_right k ht'
      omega
    · have ht' : t.val + 1 ≤ M / k := by
        simp only [m, hcr, ↓reduceIte] at ht
        omega
      have hmul : (t.val + 1) * k ≤ (M / k) * k := Nat.mul_le_mul_right k ht'
      have hadd : t.val * k + k = (t.val + 1) * k := by rw [Nat.succ_mul]
      have hc : c.val < k := c.isLt
      omega
  symm
  calc m = (Finset.univ : Finset (Fin m)).card := by simp
    _ = (Finset.univ.filter (fun i : Fin M => i.val % k = c.val)).card := by
      refine Finset.card_bij
        (fun (t : Fin m) _ => (⟨t.val * k + c.val, hlt_M t⟩ : Fin M)) ?_ ?_ ?_
      · intro t _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt c.isLt]
      · intro t₁ _ t₂ _ heq
        have hval : t₁.val * k + c.val = t₂.val * k + c.val := congrArg Fin.val heq
        have hmul : t₁.val * k = t₂.val * k := Nat.add_right_cancel hval
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right hk hmul)
      · intro i hi
        have hmod : i.val % k = c.val := (Finset.mem_filter.mp hi).2
        have hi_eq : (i.val / k) * k + c.val = i.val := by
          rw [← hmod, Nat.mul_comm]
          exact Nat.div_add_mod i.val k
        have hdiv_lt : i.val / k < m := by
          have hi_lt : i.val < M := i.isLt
          by_cases hcr : c.val < M % k
          · simp only [m, hcr, ↓reduceIte]
            by_contra hge
            have h1 : M / k + 1 ≤ i.val / k := by omega
            have h2 : (M / k + 1) * k ≤ (i.val / k) * k := Nat.mul_le_mul_right k h1
            have h3 : M % k < k := Nat.mod_lt M hk
            have h4 : (M / k + 1) * k = (M / k) * k + k := by rw [Nat.succ_mul]
            omega
          · simp only [m, hcr, ↓reduceIte]
            by_contra hge
            have h1 : M / k ≤ i.val / k := by omega
            have h2 : (M / k) * k ≤ (i.val / k) * k := Nat.mul_le_mul_right k h1
            omega
        refine ⟨⟨i.val / k, hdiv_lt⟩, Finset.mem_univ _, Fin.ext hi_eq⟩

/-- Cyclically assigning colors `Fin k` along an enumeration yields a balanced coloring. -/
lemma cyclic_isBalanced {W : Type*} [Fintype W] {k : ℕ} (hk : 0 < k) :
    ∃ f : W → Fin k, IsBalancedColoring f := by
  let M := Fintype.card W
  let e : W ≃ Fin M := Fintype.equivFin W
  let f : W → Fin k := fun w => ⟨(e w).val % k, Nat.mod_lt _ hk⟩
  refine ⟨f, fun c₁ c₂ => ?_⟩
  have hcard : ∀ c : Fin k,
      (KCover.colorClass f c).card =
        if c.val < M % k then M / k + 1 else M / k := by
    intro c
    rw [← card_fin_mod_eq (M := M) hk c]
    refine Finset.card_bij (fun w _ => e w) ?_ ?_ ?_
    · intro w hw
      have hfw : f w = c := (Finset.mem_filter.mp hw).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact congrArg Fin.val hfw
    · intro w₁ _ w₂ _ heq
      exact e.injective heq
    · intro i hi
      refine ⟨e.symm i, ?_, e.apply_symm_apply i⟩
      have hmod : i.val % k = c.val := (Finset.mem_filter.mp hi).2
      simp only [KCover.colorClass, Finset.mem_filter, Finset.mem_univ, true_and, f]
      exact Fin.ext (by simpa using hmod)
  rw [hcard c₁, hcard c₂]
  split_ifs <;> omega

/-- **Exterior-Degree Obstruction Lemma** (Section 7):
if `S ⊆ X` satisfies `k < S.card + j` (`1 ≤ j ≤ k`) and every `x ∈ S` has at least `j`
exterior neighbors outside `X`, then `X` admits a plain `k`-cover and balanced exterior
coloring with no `H`-coloring extension injective on `X`. -/
theorem exterior_obstruction_of_high_extDeg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k j : ℕ}
    (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (X S : Finset V) (hSX : S ⊆ X) (hcard : k < S.card + j)
    (hext : ∀ x ∈ S, j ≤ extDeg G X x) :
    ∃ (H : KCover G (Fin k) k) (f_ext : {v : V // v ∉ X} → Fin k),
      H.IsPlain ∧
      (∀ v : {v : V // v ∉ X}, f_ext v ∈ H.list v.1) ∧
      (∀ u v : {v : V // v ∉ X}, G.Adj u.1 v.1 → ¬ H.bad u.1 v.1 (f_ext u) (f_ext v)) ∧
      IsBalancedColoring f_ext ∧
      ¬ ∃ f : V → Fin k,
          H.IsColoring f ∧
          (∀ (v : V) (hv : v ∉ X), f v = f_ext ⟨v, hv⟩) ∧
          Set.InjOn f (X : Set V) := by
  classical
  have hk_pos : 0 < k := by omega
  obtain ⟨f_ext, hf_bal⟩ := cyclic_isBalanced (W := {v : V // v ∉ X}) hk_pos
  -- For each `x ∈ S`, choose `j` distinct exterior neighbors of `x` indexed by `Fin j`.
  have hpick : ∀ x ∈ S,
      ∃ φ : Fin j → V,
        Function.Injective φ ∧ ∀ idx : Fin j, φ idx ∈ extNeighbors G X x := by
    intro x hx
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (hext x hx)
    let eT : Fin j ≃ T :=
      (finCongr (by simpa using hTcard.symm)).trans (Fintype.equivFin T).symm
    refine ⟨fun idx => (eT idx).1, ?_, fun idx => hTsub (eT idx).2⟩
    intro a b hab
    exact eT.injective (Subtype.ext hab)
  choose φ hφ_inj hφ_mem using hpick
  -- Directed forbidding relation from `x ∈ S` to its chosen exterior neighbor `y = φ x hx idx`.
  let forbids : V → V → Fin k → Fin k → Prop := fun x y a b =>
    ∃ (hx : x ∈ S) (idx : Fin j),
      φ x hx idx = y ∧
      a = ⟨idx.val, lt_of_lt_of_le idx.isLt hjk⟩ ∧
      ∃ hy : y ∉ X, b = f_ext ⟨y, hy⟩
  have hforb_memX : ∀ {x y a b}, forbids x y a b → x ∈ X := by
    rintro x y a b ⟨hx, _, _, _, _, _⟩
    exact hSX hx
  have hforb_notX : ∀ {x y a b}, forbids x y a b → y ∉ X := by
    rintro x y a b ⟨_, _, _, _, hy, _⟩
    exact hy
  have hforb_adj : ∀ {x y a b}, forbids x y a b → G.Adj x y := by
    rintro x y a b ⟨hx, idx, rfl, _, _, _⟩
    have hmem : φ x hx idx ∈ G.neighborFinset x \ X := hφ_mem x hx idx
    exact (G.mem_neighborFinset x _).mp (Finset.mem_sdiff.mp hmem).1
  let H : KCover G (Fin k) k :=
    { list := fun _ => Finset.univ
      list_card := fun _ => by simp
      bad := fun u v a b => forbids u v a b ∨ forbids v u b a
      bad_symm := fun h => h.symm
      bad_adj := by
        intro u v a b h
        rcases h with h | h
        · exact hforb_adj h
        · exact (hforb_adj h).symm
      bad_mem_left := fun _ => Finset.mem_univ _
      bad_right_unique := by
        intro u v a b₁ b₂ h₁ h₂
        rcases h₁ with h₁ | h₁
        · rcases h₂ with h₂ | h₂
          · rcases h₁ with ⟨_, _, _, _, hy₁, rfl⟩
            rcases h₂ with ⟨_, _, _, _, hy₂, rfl⟩
            rfl
          · exact False.elim (hforb_notX h₂ (hforb_memX h₁))
        · rcases h₂ with h₂ | h₂
          · exact False.elim (hforb_notX h₁ (hforb_memX h₂))
          · rcases h₁ with ⟨hv₁, idx₁, hφ₁, rfl, _, _⟩
            rcases h₂ with ⟨hv₂, idx₂, hφ₂, rfl, _, _⟩
            have hidx : idx₁ = idx₂ := hφ_inj v hv₁ (hφ₁.trans hφ₂.symm)
            rw [hidx] }
  refine ⟨H, f_ext, fun _ _ => rfl, fun _ => Finset.mem_univ _, ?_, hf_bal, ?_⟩
  · intro u v _ hbad
    rcases hbad with h | h
    · exact u.2 (hforb_memX h)
    · exact v.2 (hforb_memX h)
  · rintro ⟨f, hf_col, hf_ext, hf_inj⟩
    -- Every `x ∈ S` must avoid `{0, ..., j - 1}`, hence `j ≤ (f x).val`.
    have hge : ∀ x ∈ S, j ≤ (f x).val := by
      intro x hx
      by_contra hlt
      have hlt' : (f x).val < j := by omega
      let idx : Fin j := ⟨(f x).val, hlt'⟩
      let y : V := φ x hx idx
      have hy_ext : y ∈ extNeighbors G X x := hφ_mem x hx idx
      have hy_adj : G.Adj x y := (G.mem_neighborFinset x y).mp (Finset.mem_sdiff.mp hy_ext).1
      have hy_notX : y ∉ X := (Finset.mem_sdiff.mp hy_ext).2
      have hbad : H.bad x y (f x) (f y) := by
        left
        refine ⟨hx, idx, rfl, Fin.ext rfl, hy_notX, hf_ext y hy_notX⟩
      exact hf_col.2 x y hy_adj hbad
    -- Therefore `f` maps `S` injectively into `{c : Fin k | j ≤ c.val}`, which has size `k - j`.
    let highColors : Finset (Fin k) := Finset.univ.filter (fun c : Fin k => j ≤ c.val)
    have hsub : S.image f ⊆ highColors := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨x, hx, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge x hx⟩
    have hinjS : Set.InjOn f (S : Set V) := hf_inj.mono (by exact_mod_cast hSX)
    have hcard_img : (S.image f).card = S.card := Finset.card_image_of_injOn hinjS
    have hcard_high : highColors.card = k - j := by
      let lowColors : Finset (Fin k) := Finset.univ.filter (fun c : Fin k => ¬ (j ≤ c.val))
      have hpart : highColors.card + lowColors.card = (Finset.univ : Finset (Fin k)).card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not _ _ _),
          Finset.filter_union_filter_not_eq]
      have hlow : lowColors.card = j := by
        symm
        calc j = (Finset.univ : Finset (Fin j)).card := by simp
          _ = lowColors.card := by
            refine Finset.card_bij
              (fun (t : Fin j) _ => (⟨t.val, lt_of_lt_of_le t.isLt hjk⟩ : Fin k)) ?_ ?_ ?_
            · intro t _
              simp only [lowColors, Finset.mem_filter, Finset.mem_univ, true_and]
              have := t.isLt
              omega
            · intro t₁ _ t₂ _ heq
              exact Fin.ext (by simpa using congrArg Fin.val heq)
            · intro c hc
              have hclt : c.val < j := by
                have := (Finset.mem_filter.mp hc).2
                omega
              exact ⟨⟨c.val, hclt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      have huniv : (Finset.univ : Finset (Fin k)).card = k := by simp
      omega
    have hle : S.card ≤ k - j := by
      rw [← hcard_img, ← hcard_high]
      exact Finset.card_le_card hsub
    have _ := hj1
    omega

/-- Convenient reformulation: to prove `HasExteriorObstruction G k` (`1 ≤ k`), it suffices
to derive a contradiction for every `k`-set `X` satisfying `|{x ∈ X | extDeg G X x < j}| ≥ j`
for all `1 ≤ j ≤ k`. -/
theorem hasExteriorObstruction_of_forall_low_extDeg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hcontra : ∀ X : Finset V, X.card = k →
      (∀ j : ℕ, 1 ≤ j → j ≤ k →
        j ≤ (X.filter (fun x => extDeg G X x < j)).card) → False) :
    HasExteriorObstruction G k := by
  intro X hX
  by_contra hno
  have hall : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      j ≤ (X.filter (fun x => extDeg G X x < j)).card := by
    intro j hj1 hjk
    by_contra hlt
    let L := X.filter (fun x => extDeg G X x < j)
    let S := X.filter (fun x => ¬ (extDeg G X x < j))
    have hpart : L.card + S.card = X.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not _ _ _),
        Finset.filter_union_filter_not_eq]
    have hLlt : L.card < j := Nat.lt_of_not_ge hlt
    have hcard : k < S.card + j := by omega
    have hSX : S ⊆ X := Finset.filter_subset _ _
    have hext : ∀ x ∈ S, j ≤ extDeg G X x := by
      intro x hx
      have := (Finset.mem_filter.mp hx).2
      omega
    exact hno (exterior_obstruction_of_high_extDeg G hk hj1 hjk X S hSX hcard hext)
  exact hcontra X hX hall

end LinearDP.BarriersAndInvolution
