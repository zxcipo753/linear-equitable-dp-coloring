module

public import LinearDP.GeneralDP.BoardPrep

@[expose] public section

/-!
# Switches, Atoms, and Conditional Avoidance (Section 4)

Defines the uniform residual sample space `Ω_set`, the involutive single-row
switch `switchRow`, the single-row choice lower bound `ℓ_a + 1` (Eqs. (6)–(7)),
the residual conflict atoms and dependency graph, and the 2-step reversible
switch proof of conditional avoidance `Pr(E | Ω₀) ≤ p_E` (Eq. (8)).
-/

namespace LinearDP.GeneralDP

open LinearDP.SpecGate LinearDP.Contracts

/-! ## PreparedBoard Accessors and `ℓ_a` -/

namespace PreparedBoard

variable {P : CoreParams} {G : SimpleGraph (Fin P.n)} {H : KCover G ℕ P.k}

def V_fin (bd : PreparedBoard P H) : Finset (Fin P.n) := Finset.univ \ bd.R_fix
def P_set (bd : PreparedBoard P H) : Finset (Slot ℕ P.m) := bd.R_fix.image bd.p_fix
noncomputable def B (bd : PreparedBoard P H) (v : Fin P.n) : Finset (Slot ℕ P.m) :=
  rawRow P H bd.R_fix bd.p_fix v
noncomputable def σ (bd : PreparedBoard P H) (a : Slot ℕ P.m) : ℕ :=
  supp P H bd.R_fix bd.p_fix a
noncomputable def ℓ (bd : PreparedBoard P H) (a : Slot ℕ P.m) : ℚ :=
  max P.L ((bd.σ a : ℚ) - (P.d : ℚ) - 1)

lemma hV_card (bd : PreparedBoard P H) : bd.V_fin.card = P.n - bd.R_fix.card := by
  simp [V_fin, Finset.card_sdiff]

lemma hP_card (bd : PreparedBoard P H) : bd.P_set.card = bd.R_fix.card :=
  Finset.card_image_of_injOn bd.hinj

lemma hL_le_ell (bd : PreparedBoard P H) (a : Slot ℕ P.m) : P.L ≤ bd.ℓ a :=
  le_max_left _ _

lemma hell_pos (bd : PreparedBoard P H) (a : Slot ℕ P.m) : 0 < bd.ℓ a :=
  lt_of_lt_of_le P.hL_pos (bd.hL_le_ell a)

lemma hsigma_le_ell (bd : PreparedBoard P H) (a : Slot ℕ P.m) :
    (bd.σ a : ℚ) ≤ bd.ℓ a + (P.d : ℚ) + 1 := by
  have h : (bd.σ a : ℚ) - (P.d : ℚ) - 1 ≤ bd.ℓ a := le_max_right _ _
  linarith

/-! ## Sample Space `Ω_set` -/

/-- Per-row allowed slot set: `B v` on `V_fin`, and `{p_fix v}` on `R_fix`. -/
noncomputable def allowed (bd : PreparedBoard P H) (v : Fin P.n) : Finset (Slot ℕ P.m) := by
  classical
  exact if v ∈ bd.V_fin then bd.B v else {bd.p_fix v}

/-- The finite sample space `Ω` of all quota-independent full slot injections extending
`(R_fix, p_fix)` on `V_fin`. -/
noncomputable def Ω_set (bd : PreparedBoard P H) : Finset (Fin P.n → Slot ℕ P.m) := by
  classical
  exact (Fintype.piFinset bd.allowed).filter
    (fun ω => Function.Injective ω ∧ QuotaIndep P.m P.r (Finset.univ.image ω))

lemma mem_Ω_set (bd : PreparedBoard P H) {ω : Fin P.n → Slot ℕ P.m} :
    ω ∈ bd.Ω_set ↔
      (∀ v ∈ bd.V_fin, ω v ∈ bd.B v) ∧
      (∀ u ∈ bd.R_fix, ω u = bd.p_fix u) ∧
      Function.Injective ω ∧
      QuotaIndep P.m P.r (Finset.univ.image ω) := by
  classical
  unfold Ω_set allowed
  simp only [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨hall, hinj, hind⟩
    refine ⟨?_, ?_, hinj, hind⟩
    · intro v hv
      simpa [hv] using hall v
    · intro u hu
      have hun : u ∉ bd.V_fin := by simp [V_fin, hu]
      simpa [hun] using hall u
  · rintro ⟨hV, hR, hinj, hind⟩
    refine ⟨?_, hinj, hind⟩
    intro v
    by_cases hv : v ∈ bd.V_fin
    · simpa [hv] using hV v hv
    · have hvR : v ∈ bd.R_fix := by
        simpa [V_fin] using hv
      simpa [hv] using hR v hvR

lemma Ω_set_nonempty (bd : PreparedBoard P H) : bd.Ω_set.Nonempty := by
  classical
  obtain ⟨f, hfinj, hfB, hfindep⟩ := bd.hrado
  let ω : Fin P.n → Slot ℕ P.m := fun v => if v ∈ bd.V_fin then f v else bd.p_fix v
  refine ⟨ω, (bd.mem_Ω_set).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro v hv
    simpa [ω, hv, B] using hfB v hv
  · intro u hu
    have hun : u ∉ bd.V_fin := by simp [V_fin, hu]
    simp [ω, hun]
  · intro x y hxy
    by_cases hx : x ∈ bd.V_fin <;> by_cases hy : y ∈ bd.V_fin
    · simp only [ω, hx, hy, ↓reduceIte] at hxy
      exact hfinj hx hy hxy
    · exfalso
      have hyR : y ∈ bd.R_fix := by simpa [V_fin] using hy
      simp only [ω, hx, hy, ↓reduceIte] at hxy
      have hdisj := disjoint_image_rawRow P H bd.R_fix bd.p_fix x
      exact Finset.disjoint_left.mp hdisj
        (Finset.mem_image_of_mem bd.p_fix hyR) (hxy ▸ hfB x hx)
    · exfalso
      have hxR : x ∈ bd.R_fix := by simpa [V_fin] using hx
      simp only [ω, hx, hy, ↓reduceIte] at hxy
      have hdisj := disjoint_image_rawRow P H bd.R_fix bd.p_fix y
      exact Finset.disjoint_left.mp hdisj
        (Finset.mem_image_of_mem bd.p_fix hxR) (hxy.symm ▸ hfB y hy)
    · have hxR : x ∈ bd.R_fix := by simpa [V_fin] using hx
      have hyR : y ∈ bd.R_fix := by simpa [V_fin] using hy
      simp only [ω, hx, hy, ↓reduceIte] at hxy
      exact bd.hinj hxR hyR hxy
  · have himg : Finset.univ.image ω = bd.R_fix.image bd.p_fix ∪ bd.V_fin.image f := by
      ext c
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨v, rfl⟩
        by_cases hv : v ∈ bd.V_fin
        · right; exact ⟨v, hv, by simp [ω, hv]⟩
        · left
          have hvR : v ∈ bd.R_fix := by simpa [V_fin] using hv
          exact ⟨v, hvR, by simp [ω, hv]⟩
      · rintro (⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩)
        · have hun : u ∉ bd.V_fin := by simp [V_fin, hu]
          exact ⟨u, by simp [ω, hun]⟩
        · exact ⟨v, by simp [ω, hv]⟩
    rw [himg]
    exact hfindep

end PreparedBoard

/-! ## Single-Row Switch `switchRow` and Algebraic Restoration -/

/-- Move row `u` to slot `x`, exchanging with the unique holder of `x` if `x` is occupied. -/
noncomputable def switchRow {n m : ℕ} (ω : Fin n → Slot ℕ m) (u : Fin n) (x : Slot ℕ m) :
    Fin n → Slot ℕ m := by
  classical
  exact if h : ∃ w : Fin n, ω w = x then
    ω ∘ Equiv.swap u (Classical.choose h)
  else
    Function.update ω u x

lemma switchRow_apply_self {n m : ℕ} (ω : Fin n → Slot ℕ m) (u : Fin n) (x : Slot ℕ m) :
    switchRow ω u x u = x := by
  classical
  unfold switchRow
  split_ifs with h
  · simp [Classical.choose_spec h]
  · simp

lemma switchRow_injective {n m : ℕ} {ω : Fin n → Slot ℕ m} (hω : Function.Injective ω)
    (u : Fin n) (x : Slot ℕ m) : Function.Injective (switchRow ω u x) := by
  classical
  unfold switchRow
  split_ifs with h
  · exact hω.comp (Equiv.swap u (Classical.choose h)).injective
  · intro z₁ z₂ hz
    by_cases h1 : z₁ = u <;> by_cases h2 : z₂ = u
    · rw [h1, h2]
    · exfalso
      rw [h1, Function.update_self, Function.update_of_ne h2] at hz
      exact h ⟨z₂, hz.symm⟩
    · exfalso
      rw [h2, Function.update_self, Function.update_of_ne h1] at hz
      exact h ⟨z₁, hz⟩
    · rw [Function.update_of_ne h1, Function.update_of_ne h2] at hz
      exact hω hz

lemma switchRow_involutive {n m : ℕ} {ω : Fin n → Slot ℕ m} (hω : Function.Injective ω)
    (u : Fin n) (x : Slot ℕ m) :
    switchRow (switchRow ω u x) u (ω u) = ω := by
  classical
  unfold switchRow
  split_ifs with h h₁ h₂
  · set w := Classical.choose h
    have hinj1 : Function.Injective (ω ∘ Equiv.swap u w) := hω.comp (Equiv.swap u w).injective
    have hch_eq : Classical.choose h₁ = w := by
      apply hinj1
      rw [Classical.choose_spec h₁]
      simp
    rw [hch_eq]
    funext z
    simp [w]
  · exfalso
    apply h₁
    exact ⟨Classical.choose h, by simp⟩
  · exfalso
    rcases h₂ with ⟨w', hw'⟩
    by_cases hwu : w' = u
    · subst hwu
      simp only [Function.update_self] at hw'
      exact h ⟨w', hw'.symm⟩
    · simp only [Function.update_of_ne hwu] at hw'
      exact hwu (hω hw')
  · funext z
    by_cases hzu : z = u
    · subst hzu; simp
    · simp [hzu]

lemma switchRow_new_cell {n m : ℕ} (ω : Fin n → Slot ℕ m) (u : Fin n) (x : Slot ℕ m)
    (z : Fin n) (hne : switchRow ω u x z ≠ ω z) :
    z = u ∨ switchRow ω u x z = ω u := by
  classical
  unfold switchRow at hne ⊢
  split_ifs at hne ⊢ with h
  · set w := Classical.choose h
    by_cases hzu : z = u
    · exact Or.inl hzu
    · by_cases hzw : z = w
      · right; subst hzw; simp
      · exfalso
        apply hne
        simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hzu hzw]
  · by_cases hzu : z = u
    · exact Or.inl hzu
    · exfalso
      apply hne
      simp [hzu]

lemma switchRow_apply_of_ne {n m : ℕ} (ω : Fin n → Slot ℕ m) (u v : Fin n) (x : Slot ℕ m)
    (hvu : v ≠ u) (hvx : ω v ≠ x) : switchRow ω u x v = ω v := by
  classical
  unfold switchRow
  split_ifs with h
  · have hvw : v ≠ Classical.choose h := by
      intro heq
      apply hvx
      rw [heq]
      exact Classical.choose_spec h
    simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hvu hvw]
  · simp [hvu]

/-! ## Single-Row Choice Count Lower Bound (Eqs. (6)–(7)) -/

namespace PreparedBoard

variable {P : CoreParams} {G : SimpleGraph (Fin P.n)} {H : KCover G ℕ P.k}

/-- Valid destinations `x ∈ B u` keeping `switchRow ω u x ∈ Ω_set`. -/
noncomputable def validDests (bd : PreparedBoard P H) (ω : Fin P.n → Slot ℕ P.m)
    (u : Fin P.n) : Finset (Slot ℕ P.m) := by
  classical
  exact (bd.B u).filter (fun x => switchRow ω u x ∈ bd.Ω_set)

/-- Occupied exchange validity: if `ω w = x ∈ B u` and `ω u ∈ B w`, then `x ∈ validDests ω u`. -/
lemma mem_validDests_of_occ (bd : PreparedBoard P H) {ω : Fin P.n → Slot ℕ P.m}
    (hω : ω ∈ bd.Ω_set) {u w : Fin P.n} (hu : u ∈ bd.V_fin)
    (hxB : ω w ∈ bd.B u) (haB : ω u ∈ bd.B w) :
    ω w ∈ bd.validDests ω u := by
  classical
  rcases (bd.mem_Ω_set).mp hω with ⟨hV, hR, hinj, hind⟩
  have hwV : w ∈ bd.V_fin := by
    by_contra hwNot
    have hwR : w ∈ bd.R_fix := by simpa [V_fin] using hwNot
    have hdisj := disjoint_image_rawRow P H bd.R_fix bd.p_fix u
    exact Finset.disjoint_left.mp hdisj
      (Finset.mem_image.mpr ⟨w, hwR, (hR w hwR).symm⟩) hxB
  have hsw_eq : switchRow ω u (ω w) = ω ∘ Equiv.swap u w := by
    unfold switchRow
    have hex : ∃ w' : Fin P.n, ω w' = ω w := ⟨w, rfl⟩
    simp only [hex, ↓reduceDIte]
    have hch : Classical.choose hex = w := hinj (Classical.choose_spec hex)
    rw [hch]
  refine Finset.mem_filter.mpr ⟨hxB, (bd.mem_Ω_set).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro z hz
    rw [hsw_eq]
    by_cases hzu : z = u
    · subst hzu; simpa using hxB
    · by_cases hzw : z = w
      · subst hzw; simpa using haB
      · simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hzu hzw, hV z hz]
  · intro z hz
    have hzu : z ≠ u := fun h => (Finset.mem_sdiff.mp hu).2 (h ▸ hz)
    have hzw : z ≠ w := fun h => (Finset.mem_sdiff.mp hwV).2 (h ▸ hz)
    rw [hsw_eq]
    simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hzu hzw, hR z hz]
  · exact switchRow_injective hinj u (ω w)
  · rw [hsw_eq]
    have himg : Finset.univ.image (ω ∘ Equiv.swap u w) = Finset.univ.image ω := by
      ext c
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      constructor
      · rintro ⟨z, rfl⟩; exact ⟨Equiv.swap u w z, rfl⟩
      · rintro ⟨z, rfl⟩; exact ⟨Equiv.swap u w z, by simp⟩
    rw [himg]
    exact hind

/-- Free move validity: if `x ∈ B u` is unused in `ω` and not a quota loop of `im(ω) \ {ω u}`,
then `x ∈ validDests ω u`. -/
lemma mem_validDests_of_free (bd : PreparedBoard P H) (hQR : QuotaRadoContract)
    {ω : Fin P.n → Slot ℕ P.m} (hω : ω ∈ bd.Ω_set) {u : Fin P.n} (hu : u ∈ bd.V_fin)
    {x : Slot ℕ P.m} (hxB : x ∈ bd.B u) (hxFree : x ∉ Finset.univ.image ω)
    (hxNotLoop : x ∉ allQuotaLoops P.m P.r ((Finset.univ.image ω).erase (ω u))) :
    x ∈ bd.validDests ω u := by
  classical
  rcases (bd.mem_Ω_set).mp hω with ⟨hV, hR, hinj, hind⟩
  have hnoex : ¬ ∃ w : Fin P.n, ω w = x := by
    rintro ⟨w, rfl⟩
    exact hxFree (Finset.mem_image_of_mem ω (Finset.mem_univ w))
  have hsw_eq : switchRow ω u x = Function.update ω u x := by
    unfold switchRow
    simp only [hnoex, ↓reduceDIte]
  let P_minus : Finset (Slot ℕ P.m) := (Finset.univ.image ω).erase (ω u)
  have hP_indep : QuotaIndep P.m P.r P_minus :=
    hQR.2.1 P.m P.r P_minus (Finset.univ.image ω) (Finset.erase_subset _ _) hind
  have hP_card : P_minus.card < (P.m - 1) * P.k + P.r := by
    rw [P.hn_eq]
    have himg_card : (Finset.univ.image ω).card = P.n := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hmem_a : ω u ∈ Finset.univ.image ω := Finset.mem_image_of_mem ω (Finset.mem_univ u)
    rw [Finset.card_erase_of_mem hmem_a, himg_card]
    have := P.hn_pos
    omega
  have hx_notP : x ∉ P_minus := fun h => hxFree (Finset.mem_of_mem_erase h)
  have hloop_iff :=
    (hQR.2.2.2.2.2.1 P.m P.k P.r P.hm_pos P.hk P.hr_pos P.hr_le P_minus hP_indep hP_card).1
  have hind_ins : QuotaIndep P.m P.r (insert x P_minus) := by
    by_contra hnot
    exact hxNotLoop ((hloop_iff x hx_notP).mp hnot)
  have himg_upd : Finset.univ.image (Function.update ω u x) = insert x P_minus := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase, P_minus]
    constructor
    · rintro ⟨z, rfl⟩
      by_cases hzu : z = u
      · left; subst hzu; simp
      · right
        simp only [Function.update_of_ne hzu]
        exact ⟨fun heq => hzu (hinj heq), ⟨z, rfl⟩⟩
    · rintro (rfl | ⟨hne, ⟨z, rfl⟩⟩)
      · exact ⟨u, by simp⟩
      · have hzu : z ≠ u := fun h => hne (h ▸ rfl)
        exact ⟨z, by simp [hzu]⟩
  refine Finset.mem_filter.mpr ⟨hxB, (bd.mem_Ω_set).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro z hz
    rw [hsw_eq]
    by_cases hzu : z = u
    · subst hzu; simpa using hxB
    · simp [hzu, hV z hz]
  · intro z hz
    have hzu : z ≠ u := fun h => (Finset.mem_sdiff.mp hu).2 (h ▸ hz)
    rw [hsw_eq]
    simp [hzu, hR z hz]
  · exact switchRow_injective hinj u x
  · rw [hsw_eq, himg_upd]
    exact hind_ins

/-- Exact single-row switch lower bound (Eq. (6)): `σ(ω u) + |B u| ≤ |validDests ω u| + h + s`. -/
lemma single_row_switch_count (bd : PreparedBoard P H) (hQR : QuotaRadoContract)
    {ω : Fin P.n → Slot ℕ P.m} (hω : ω ∈ bd.Ω_set) {u : Fin P.n} (hu : u ∈ bd.V_fin) :
    bd.σ (ω u) + (bd.B u).card ≤ (bd.validDests ω u).card + bd.V_fin.card + P.s := by
  classical
  rcases (bd.mem_Ω_set).mp hω with ⟨hV, hR, hinj, hind⟩
  let Occ : Finset (Slot ℕ P.m) := bd.V_fin.image ω
  let P_minus : Finset (Slot ℕ P.m) := (Finset.univ.image ω).erase (ω u)
  let Loops : Finset (Slot ℕ P.m) := allQuotaLoops P.m P.r P_minus
  let D_free : Finset (Slot ℕ P.m) := (bd.B u \ Occ) \ Loops
  let D_occ : Finset (Slot ℕ P.m) := bd.B u ∩ Occ
  let Acc : Finset (Fin P.n) := bd.V_fin.filter (fun w => ω u ∈ bd.B w)
  let Acc_in : Finset (Fin P.n) := Acc.filter (fun w => ω w ∈ D_occ)
  have hP_indep : QuotaIndep P.m P.r P_minus :=
    hQR.2.1 P.m P.r P_minus (Finset.univ.image ω) (Finset.erase_subset _ _) hind
  have hP_card : P_minus.card < (P.m - 1) * P.k + P.r := by
    rw [P.hn_eq]
    have himg_card : (Finset.univ.image ω).card = P.n := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hmem_a : ω u ∈ Finset.univ.image ω := Finset.mem_image_of_mem ω (Finset.mem_univ u)
    rw [Finset.card_erase_of_mem hmem_a, himg_card]
    have := P.hn_pos
    omega
  have hLoops_card : Loops.card ≤ P.s :=
    (hQR.2.2.2.2.2.1 P.m P.k P.r P.hm_pos P.hk P.hr_pos P.hr_le P_minus hP_indep hP_card).2.1
  -- (1) |B u| ≤ |D_free| + |D_occ| + s
  have hBu_le : (bd.B u).card ≤ D_free.card + D_occ.card + P.s := by
    have hsplit : (bd.B u \ Occ).card + D_occ.card = (bd.B u).card :=
      Finset.card_sdiff_add_card_inter (bd.B u) Occ
    have hdiff : (bd.B u \ Occ).card ≤ D_free.card + Loops.card := by
      have hsub : (bd.B u \ Occ).card - Loops.card ≤ D_free.card :=
        Finset.le_card_sdiff Loops (bd.B u \ Occ)
      omega
    omega
  -- (2) Every x ∈ D_free is free in univ.image ω, hence in validDests ω u
  have hDfree_sub : D_free ⊆ bd.validDests ω u := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hx1, hxNotLoop⟩
    rcases Finset.mem_sdiff.mp hx1 with ⟨hxB, hxNotOcc⟩
    have hxFree : x ∉ Finset.univ.image ω := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨w, _, rfl⟩
      by_cases hw : w ∈ bd.V_fin
      · exact hxNotOcc (Finset.mem_image_of_mem ω hw)
      · have hwR : w ∈ bd.R_fix := by simpa [V_fin] using hw
        have hdisj := disjoint_image_rawRow P H bd.R_fix bd.p_fix u
        exact Finset.disjoint_left.mp hdisj
          (Finset.mem_image.mpr ⟨w, hwR, (hR w hwR).symm⟩) hxB
    exact bd.mem_validDests_of_free hQR hω hu hxB hxFree hxNotLoop
  -- (3) Every w ∈ Acc_in yields ω w ∈ validDests ω u ∩ D_occ, disjoint from D_free
  have hAccImg_sub : Acc_in.image ω ⊆ bd.validDests ω u := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
    rcases Finset.mem_filter.mp hw with ⟨hwAcc, hwDocc⟩
    have haB : ω u ∈ bd.B w := (Finset.mem_filter.mp hwAcc).2
    have hxB : ω w ∈ bd.B u := (Finset.mem_inter.mp hwDocc).1
    exact bd.mem_validDests_of_occ hω hu hxB haB
  have hdisj_valid : Disjoint D_free (Acc_in.image ω) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hxNotOcc : x ∉ Occ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx1).1).2
    rcases Finset.mem_image.mp hx2 with ⟨w, hw, rfl⟩
    have hwDocc : ω w ∈ D_occ := (Finset.mem_filter.mp hw).2
    exact hxNotOcc (Finset.mem_inter.mp hwDocc).2
  have hvalid_ge : D_free.card + Acc_in.card ≤ (bd.validDests ω u).card := by
    have hcard_img : (Acc_in.image ω).card = Acc_in.card :=
      Finset.card_image_of_injective _ hinj
    rw [← hcard_img, ← Finset.card_union_of_disjoint hdisj_valid]
    exact Finset.card_le_card (Finset.union_subset hDfree_sub hAccImg_sub)
  -- (4) Acc.card + D_occ.card ≤ Acc_in.card + V_fin.card
  have hAcc_bound : Acc.card + D_occ.card ≤ Acc_in.card + bd.V_fin.card := by
    have hsplit_Acc : (Acc \ Acc_in).card + Acc_in.card = Acc.card := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)]
    have himg_sdiff : (Acc \ Acc_in).image ω ⊆ Occ \ D_occ := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
      rcases Finset.mem_sdiff.mp hw with ⟨hwAcc, hwNotIn⟩
      have hwV : w ∈ bd.V_fin := (Finset.mem_filter.mp hwAcc).1
      have hwNotDocc : ω w ∉ D_occ := by
        intro hmem
        exact hwNotIn (Finset.mem_filter.mpr ⟨hwAcc, hmem⟩)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem ω hwV, hwNotDocc⟩
    have hsdiff_le : (Acc \ Acc_in).card ≤ (Occ \ D_occ).card := by
      rw [← Finset.card_image_of_injective (Acc \ Acc_in) hinj]
      exact Finset.card_le_card himg_sdiff
    have hOcc_card : Occ.card = bd.V_fin.card := Finset.card_image_of_injective _ hinj
    have hOcc_split : (Occ \ D_occ).card + D_occ.card = Occ.card :=
      Finset.card_sdiff_add_card_eq_card Finset.inter_subset_right
    omega
  have hσ_eq : bd.σ (ω u) = Acc.card := rfl
  omega

/-- Unified single-row choice bound `ℓ_a + 1 ≤ |validDests ω u|` across Case H and Case U. -/
lemma card_validDests_ge (bd : PreparedBoard P H) (hQR : QuotaRadoContract)
    {ω : Fin P.n → Slot ℕ P.m} (hω : ω ∈ bd.Ω_set) {u : Fin P.n} (hu : u ∈ bd.V_fin) :
    bd.ℓ (ω u) + 1 ≤ ((bd.validDests ω u).card : ℚ) := by
  have hcount := bd.single_row_switch_count hQR hω hu
  rcases (bd.mem_Ω_set).mp hω with ⟨hV, hR, _, hind⟩
  have haB : ω u ∈ bd.B u := hV u hu
  have hσ_pos : 1 ≤ bd.σ (ω u) := by
    classical
    unfold σ supp
    exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, haB⟩⟩
  rcases bd.hboard with ⟨hH_row, hH_supp⟩ | hU_row
  · -- Case H
    have hBu : bd.V_fin.card + P.s ≤ (bd.B u).card + P.d := hH_row u hu
    have hσ_le : bd.σ (ω u) ≤ (bd.validDests ω u).card + P.d := by omega
    have hsub_ins : insert (ω u) bd.P_set ⊆ Finset.univ.image ω := by
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hcP
      · exact Finset.mem_image_of_mem ω (Finset.mem_univ u)
      · rcases Finset.mem_image.mp hcP with ⟨w, hwR, rfl⟩
        exact Finset.mem_image.mpr ⟨w, Finset.mem_univ w, hR w hwR⟩
    have hα_indep : QuotaIndep P.m P.r (insert (ω u) bd.P_set) :=
      hQR.2.1 P.m P.r _ _ hsub_ins hind
    have hσ_ge_A1 : P.A + 1 ≤ (bd.σ (ω u) : ℚ) := hH_supp (ω u) hσ_pos hα_indep
    have hσ_q : (bd.σ (ω u) : ℚ) ≤ ((bd.validDests ω u).card : ℚ) + (P.d : ℚ) := by
      exact_mod_cast hσ_le
    unfold ℓ
    have hA := P.hA_eq_L_add_d
    rcases max_cases P.L ((bd.σ (ω u) : ℚ) - (P.d : ℚ) - 1) with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;>
      linarith
  · -- Case U
    have hBu_q : (bd.V_fin.card : ℚ) + (P.s : ℚ) + P.L ≤ ((bd.B u).card : ℚ) := hU_row u hu
    have hcount_q :
        (bd.σ (ω u) : ℚ) + ((bd.B u).card : ℚ) ≤
          ((bd.validDests ω u).card : ℚ) + (bd.V_fin.card : ℚ) + (P.s : ℚ) := by
      exact_mod_cast hcount
    have hσ_pos_q : (1 : ℚ) ≤ (bd.σ (ω u) : ℚ) := by exact_mod_cast hσ_pos
    have hL_pos := P.hL_pos
    have hd_nonneg : (0 : ℚ) ≤ (P.d : ℚ) := Nat.cast_nonneg _
    have hvalid_ge : (bd.σ (ω u) : ℚ) + P.L ≤ ((bd.validDests ω u).card : ℚ) := by linarith
    unfold ℓ
    rcases max_cases P.L ((bd.σ (ω u) : ℚ) - (P.d : ℚ) - 1) with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;>
      linarith

/-! ## Residual Conflict Atoms, Dependency Graph, and Conditional Avoidance (Eq. (8)) -/

/-- Universe of all slots appearing in any initial row. -/
def U_all (P : CoreParams) {G : SimpleGraph (Fin P.n)} (H : KCover G ℕ P.k) :
    Finset (Slot ℕ P.m) :=
  Finset.univ.biUnion (initRow P H)

/-- Finite set of all residual conflict atoms `(u, a, v, b)` with `u < v` and `a ≠ b`. -/
noncomputable def atomFinset (bd : PreparedBoard P H) :
    Finset (Fin P.n × Slot ℕ P.m × Fin P.n × Slot ℕ P.m) := by
  classical
  exact (bd.V_fin ×ˢ U_all P H ×ˢ bd.V_fin ×ˢ U_all P H).filter (fun t =>
    t.1 < t.2.2.1 ∧
    t.2.1 ∈ bd.B t.1 ∧
    t.2.2.2 ∈ bd.B t.2.2.1 ∧
    t.2.1 ≠ t.2.2.2 ∧
    slotBad P H t.1 t.2.2.1 t.2.1 t.2.2.2)

/-- The finite type of residual conflict atoms. -/
abbrev Atom (bd : PreparedBoard P H) := {t // t ∈ bd.atomFinset}

def Atom.u {bd : PreparedBoard P H} (e : bd.Atom) : Fin P.n := e.1.1
def Atom.a {bd : PreparedBoard P H} (e : bd.Atom) : Slot ℕ P.m := e.1.2.1
def Atom.v {bd : PreparedBoard P H} (e : bd.Atom) : Fin P.n := e.1.2.2.1
def Atom.b {bd : PreparedBoard P H} (e : bd.Atom) : Slot ℕ P.m := e.1.2.2.2

lemma Atom.hu {bd : PreparedBoard P H} (e : bd.Atom) : e.u ∈ bd.V_fin := by
  classical
  have h := (Finset.mem_filter.mp e.2).1
  exact (Finset.mem_product.mp h).1

lemma Atom.hv {bd : PreparedBoard P H} (e : bd.Atom) : e.v ∈ bd.V_fin := by
  classical
  have h := (Finset.mem_filter.mp e.2).1
  exact (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp h).2).2).1

lemma Atom.hlt {bd : PreparedBoard P H} (e : bd.Atom) : e.u < e.v := by
  classical
  exact (Finset.mem_filter.mp e.2).2.1

lemma Atom.haB {bd : PreparedBoard P H} (e : bd.Atom) : e.a ∈ bd.B e.u := by
  classical
  exact (Finset.mem_filter.mp e.2).2.2.1

lemma Atom.hbB {bd : PreparedBoard P H} (e : bd.Atom) : e.b ∈ bd.B e.v := by
  classical
  exact (Finset.mem_filter.mp e.2).2.2.2.1

lemma Atom.hab {bd : PreparedBoard P H} (e : bd.Atom) : e.a ≠ e.b := by
  classical
  exact (Finset.mem_filter.mp e.2).2.2.2.2.1

lemma Atom.hbad {bd : PreparedBoard P H} (e : bd.Atom) : slotBad P H e.u e.v e.a e.b := by
  classical
  exact (Finset.mem_filter.mp e.2).2.2.2.2.2

/-- Two distinct atoms are adjacent iff they share a row or a slot. -/
def atomAdj (bd : PreparedBoard P H) (e₁ e₂ : bd.Atom) : Prop :=
  e₁ ≠ e₂ ∧
    (e₁.u = e₂.u ∨ e₁.u = e₂.v ∨ e₁.v = e₂.u ∨ e₁.v = e₂.v ∨
     e₁.a = e₂.a ∨ e₁.a = e₂.b ∨ e₁.b = e₂.a ∨ e₁.b = e₂.b)

lemma atomAdj_irrefl (bd : PreparedBoard P H) (e : bd.Atom) : ¬ bd.atomAdj e e :=
  fun h => h.1 rfl

lemma atomAdj_symm (bd : PreparedBoard P H) {e₁ e₂ : bd.Atom} (h : bd.atomAdj e₁ e₂) :
    bd.atomAdj e₂ e₁ := by
  refine ⟨h.1.symm, ?_⟩
  rcases h.2 with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
    simp [h1]

/-- Bad event of atom `e`: `ω` assigns `e.u ↦ e.a` and `e.v ↦ e.b`. -/
def atomEv (bd : PreparedBoard P H) (e : bd.Atom) (ω : Fin P.n → Slot ℕ P.m) : Prop :=
  ω e.u = e.a ∧ ω e.v = e.b

/-- Conditional avoidance bound `p_E` from Eq. (8). -/
noncomputable def atomP (bd : PreparedBoard P H) (e : bd.Atom) : ℚ :=
  min (1 / (bd.ℓ e.a * (bd.ℓ e.b + 1))) (1 / (bd.ℓ e.b * (bd.ℓ e.a + 1)))

/-- Cluster-expansion weight `w_E = (7/2) * p_E`. -/
noncomputable def atomW (bd : PreparedBoard P H) (e : bd.Atom) : ℚ :=
  (7 / 2 : ℚ) * bd.atomP e

lemma atomP_pos (bd : PreparedBoard P H) (e : bd.Atom) : 0 < bd.atomP e := by
  unfold atomP
  have ha := bd.hell_pos e.a
  have hb := bd.hell_pos e.b
  exact lt_min (by positivity) (by positivity)

lemma atomW_pos (bd : PreparedBoard P H) (e : bd.Atom) : 0 < bd.atomW e := by
  unfold atomW
  have hp := bd.atomP_pos e
  positivity

/-- Switching row `u` (holding `ω u`) cannot create any atom `F` disjoint from row `u` and
slot `ω u`. -/
lemma switchRow_preserves_not_atomEv (bd : PreparedBoard P H) {ω : Fin P.n → Slot ℕ P.m}
    {u : Fin P.n} {x : Slot ℕ P.m} {F : bd.Atom}
    (havoid : ¬ bd.atomEv F ω)
    (hFu : F.u ≠ u) (hFv : F.v ≠ u) (hFa : F.a ≠ ω u) (hFb : F.b ≠ ω u) :
    ¬ bd.atomEv F (switchRow ω u x) := by
  rintro ⟨h1, h2⟩
  apply havoid
  have hFu_eq : switchRow ω u x F.u = ω F.u := by
    by_contra hne
    rcases switchRow_new_cell ω u x F.u hne with hrow | hslot
    · exact hFu hrow
    · exact hFa (h1.symm.trans hslot)
  have hFv_eq : switchRow ω u x F.v = ω F.v := by
    by_contra hne
    rcases switchRow_new_cell ω u x F.v hne with hrow | hslot
    · exact hFv hrow
    · exact hFb (h2.symm.trans hslot)
  exact ⟨hFu_eq.symm.trans h1, hFv_eq.symm.trans h2⟩

/-- Symmetric ordered two-step switch bound: switching `u` (reserving `v`) then `v` freely
bounds `|Ω_E| ≤ |Ω₀| / (ℓ_a (ℓ_b + 1))`. -/
lemma ordered_two_step_switch_bound (bd : PreparedBoard P H) (hQR : QuotaRadoContract)
    [∀ e : bd.Atom, DecidablePred (bd.atomEv e)]
    (u v : Fin P.n) (hu : u ∈ bd.V_fin) (hv : v ∈ bd.V_fin) (huv : u ≠ v)
    (a b : Slot ℕ P.m) (D : Finset bd.Atom)
    (hD : ∀ F ∈ D,
      F.u ≠ u ∧ F.v ≠ u ∧ F.u ≠ v ∧ F.v ≠ v ∧
      F.a ≠ a ∧ F.b ≠ a ∧ F.a ≠ b ∧ F.b ≠ b) :
    (((bd.Ω_set.filter (fun ω => ∀ F ∈ D, ¬ bd.atomEv F ω)).filter
        (fun ω => ω u = a ∧ ω v = b)).card : ℚ) ≤
      (1 / (bd.ℓ a * (bd.ℓ b + 1))) *
        ((bd.Ω_set.filter (fun ω => ∀ F ∈ D, ¬ bd.atomEv F ω)).card : ℚ) := by
  set Ω₀ : Finset (Fin P.n → Slot ℕ P.m) :=
    bd.Ω_set.filter (fun ω => ∀ F ∈ D, ¬ bd.atomEv F ω)
  set Ω_E : Finset (Fin P.n → Slot ℕ P.m) :=
    Ω₀.filter (fun ω => ω u = a ∧ ω v = b)
  let step1 (ω : Fin P.n → Slot ℕ P.m) : Finset (Slot ℕ P.m) := (bd.validDests ω u).erase b
  let pairs (ω : Fin P.n → Slot ℕ P.m) : Finset (Σ _x : Slot ℕ P.m, Slot ℕ P.m) :=
    (step1 ω).sigma (fun x => bd.validDests (switchRow ω u x) v)
  let Triples : Finset (Σ _ω : Fin P.n → Slot ℕ P.m, Σ _x : Slot ℕ P.m, Slot ℕ P.m) :=
    Ω_E.sigma pairs
  let Φ : (Σ _ω : Fin P.n → Slot ℕ P.m, Σ _x : Slot ℕ P.m, Slot ℕ P.m) →
      (Fin P.n → Slot ℕ P.m) :=
    fun t => switchRow (switchRow t.1 u t.2.1) v t.2.2
  -- (1) Φ maps Triples into Ω₀
  have hmaps : Set.MapsTo Φ (Triples : Set _) (Ω₀ : Set _) := by
    intro t ht
    rcases Finset.mem_sigma.mp ht with ⟨hωE, hpair⟩
    rcases Finset.mem_sigma.mp hpair with ⟨hx1, hy2⟩
    rcases Finset.mem_filter.mp hωE with ⟨hω0, hωu, hωv⟩
    rcases Finset.mem_filter.mp hω0 with ⟨hωΩ, hωD⟩
    rcases Finset.mem_erase.mp hx1 with ⟨hxb, hx_val⟩
    have hω2Ω : Φ t ∈ bd.Ω_set := by
      have h := hy2
      unfold validDests at h
      exact (Finset.mem_filter.mp h).2
    have hω1v : switchRow t.1 u t.2.1 v = b := by
      rw [switchRow_apply_of_ne t.1 u v t.2.1 huv.symm (by rw [hωv]; exact hxb.symm), hωv]
    refine Finset.mem_filter.mpr ⟨hω2Ω, ?_⟩
    intro F hFD
    have hF := hD F hFD
    have havoid1 : ¬ bd.atomEv F (switchRow t.1 u t.2.1) :=
      bd.switchRow_preserves_not_atomEv (hωD F hFD)
        hF.1 hF.2.1 (by rw [hωu]; exact hF.2.2.2.2.1) (by rw [hωu]; exact hF.2.2.2.2.2.1)
    exact bd.switchRow_preserves_not_atomEv havoid1
      hF.2.2.1 hF.2.2.2.1 (by rw [hω1v]; exact hF.2.2.2.2.2.2.1)
      (by rw [hω1v]; exact hF.2.2.2.2.2.2.2)
  -- (2) Φ is injective on Triples via 2-step algebraic restoration
  have hinj : Set.InjOn Φ (Triples : Set _) := by
    intro t₁ ht₁ t₂ ht₂ hΦeq
    rcases Finset.mem_sigma.mp ht₁ with ⟨hωE₁, hpair₁⟩
    rcases Finset.mem_sigma.mp hpair₁ with ⟨hx₁, _⟩
    rcases Finset.mem_filter.mp hωE₁ with ⟨hω0₁, hωu₁, hωv₁⟩
    have hinj₁ : Function.Injective t₁.1 :=
      ((bd.mem_Ω_set).mp (Finset.mem_filter.mp hω0₁).1).2.2.1
    have hxb₁ : t₁.2.1 ≠ b := (Finset.mem_erase.mp hx₁).1
    have hω1v₁ : switchRow t₁.1 u t₁.2.1 v = b := by
      rw [switchRow_apply_of_ne t₁.1 u v t₁.2.1 huv.symm (by rw [hωv₁]; exact hxb₁.symm), hωv₁]
    rcases Finset.mem_sigma.mp ht₂ with ⟨hωE₂, hpair₂⟩
    rcases Finset.mem_sigma.mp hpair₂ with ⟨hx₂, _⟩
    rcases Finset.mem_filter.mp hωE₂ with ⟨hω0₂, hωu₂, hωv₂⟩
    have hinj₂ : Function.Injective t₂.1 :=
      ((bd.mem_Ω_set).mp (Finset.mem_filter.mp hω0₂).1).2.2.1
    have hxb₂ : t₂.2.1 ≠ b := (Finset.mem_erase.mp hx₂).1
    have hω1v₂ : switchRow t₂.1 u t₂.2.1 v = b := by
      rw [switchRow_apply_of_ne t₂.1 u v t₂.2.1 huv.symm (by rw [hωv₂]; exact hxb₂.symm), hωv₂]
    -- Recover y from Φ t v
    have hy_eq : t₁.2.2 = t₂.2.2 := by
      have h1 : Φ t₁ v = t₁.2.2 := switchRow_apply_self _ v t₁.2.2
      have h2 : Φ t₂ v = t₂.2.2 := switchRow_apply_self _ v t₂.2.2
      rw [← h1, ← h2, hΦeq]
    -- Restore intermediate state ω₁
    have hω1_eq : switchRow t₁.1 u t₁.2.1 = switchRow t₂.1 u t₂.2.1 := by
      have h1 : switchRow (Φ t₁) v b = switchRow t₁.1 u t₁.2.1 := by
        rw [← hω1v₁]
        exact switchRow_involutive (switchRow_injective hinj₁ u t₁.2.1) v t₁.2.2
      have h2 : switchRow (Φ t₂) v b = switchRow t₂.1 u t₂.2.1 := by
        rw [← hω1v₂]
        exact switchRow_involutive (switchRow_injective hinj₂ u t₂.2.1) v t₂.2.2
      rw [← h1, ← h2, hΦeq]
    -- Recover x from ω₁ u
    have hx_eq : t₁.2.1 = t₂.2.1 := by
      have h1 : switchRow t₁.1 u t₁.2.1 u = t₁.2.1 := switchRow_apply_self t₁.1 u t₁.2.1
      have h2 : switchRow t₂.1 u t₂.2.1 u = t₂.2.1 := switchRow_apply_self t₂.1 u t₂.2.1
      rw [← h1, ← h2, hω1_eq]
    -- Restore initial state ω
    have hω_eq : t₁.1 = t₂.1 := by
      have h1 : switchRow (switchRow t₁.1 u t₁.2.1) u a = t₁.1 := by
        rw [← hωu₁]
        exact switchRow_involutive hinj₁ u t₁.2.1
      have h2 : switchRow (switchRow t₂.1 u t₂.2.1) u a = t₂.1 := by
        rw [← hωu₂]
        exact switchRow_involutive hinj₂ u t₂.2.1
      rw [← h1, ← h2, hω1_eq]
    rcases t₁ with ⟨ω₁, x₁, y₁⟩
    rcases t₂ with ⟨ω₂, x₂, y₂⟩
    dsimp only at hω_eq hx_eq hy_eq
    subst hω_eq; subst hx_eq; subst hy_eq; rfl
  -- (3) Cardinality comparison: |Triples| ≤ |Ω₀|
  have hcard_le : Triples.card ≤ Ω₀.card :=
    Finset.card_le_card_of_injOn Φ hmaps hinj
  -- (4) Lower bound on |Triples| over ℚ
  have htriples_lb :
      (Ω_E.card : ℚ) * (bd.ℓ a * (bd.ℓ b + 1)) ≤ (Triples.card : ℚ) := by
    have hcard_eq :
        Triples.card =
          ∑ ω ∈ Ω_E, ∑ x ∈ step1 ω, (bd.validDests (switchRow ω u x) v).card := by
      unfold Triples pairs
      rw [Finset.card_sigma]
      exact Finset.sum_congr rfl (fun ω _ => Finset.card_sigma _ _)
    rw [hcard_eq]
    push_cast
    have hterm : ∀ ω ∈ Ω_E,
        bd.ℓ a * (bd.ℓ b + 1) ≤
          ∑ x ∈ step1 ω, ((bd.validDests (switchRow ω u x) v).card : ℚ) := by
      intro ω hωE
      rcases Finset.mem_filter.mp hωE with ⟨hω0, hωu, hωv⟩
      have hωΩ : ω ∈ bd.Ω_set := (Finset.mem_filter.mp hω0).1
      have hstep1_lb : bd.ℓ a ≤ ((step1 ω).card : ℚ) := by
        have hv_ge : bd.ℓ a + 1 ≤ ((bd.validDests ω u).card : ℚ) := by
          rw [← hωu]; exact bd.card_validDests_ge hQR hωΩ hu
        have herase_ge : (bd.validDests ω u).card ≤ (step1 ω).card + 1 := by
          unfold step1
          by_cases hmem : b ∈ bd.validDests ω u
          · have hpos : 1 ≤ (bd.validDests ω u).card := Finset.card_pos.mpr ⟨b, hmem⟩
            rw [Finset.card_erase_of_mem hmem]
            omega
          · rw [Finset.erase_eq_of_notMem hmem]
            omega
        have herase_q : ((bd.validDests ω u).card : ℚ) ≤ ((step1 ω).card : ℚ) + 1 := by
          exact_mod_cast herase_ge
        linarith
      have hstep2_lb : ∀ x ∈ step1 ω,
          bd.ℓ b + 1 ≤ ((bd.validDests (switchRow ω u x) v).card : ℚ) := by
        intro x hx
        rcases Finset.mem_erase.mp hx with ⟨hxb, hx_val⟩
        have hω1Ω : switchRow ω u x ∈ bd.Ω_set := by
          have h := hx_val
          unfold validDests at h
          exact (Finset.mem_filter.mp h).2
        have hω1v : switchRow ω u x v = b := by
          rw [switchRow_apply_of_ne ω u v x huv.symm (by rw [hωv]; exact hxb.symm), hωv]
        rw [← hω1v]
        exact bd.card_validDests_ge hQR hω1Ω hv
      have hsum_step2 :
          ((step1 ω).card : ℚ) * (bd.ℓ b + 1) ≤
            ∑ x ∈ step1 ω, ((bd.validDests (switchRow ω u x) v).card : ℚ) := by
        calc
          ((step1 ω).card : ℚ) * (bd.ℓ b + 1)
            = ∑ _x ∈ step1 ω, (bd.ℓ b + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ x ∈ step1 ω, ((bd.validDests (switchRow ω u x) v).card : ℚ) :=
              Finset.sum_le_sum hstep2_lb
      have hlb_pos : 0 ≤ bd.ℓ b + 1 := by linarith [bd.hell_pos b]
      calc
        bd.ℓ a * (bd.ℓ b + 1) ≤ ((step1 ω).card : ℚ) * (bd.ℓ b + 1) :=
          mul_le_mul_of_nonneg_right hstep1_lb hlb_pos
        _ ≤ ∑ x ∈ step1 ω, ((bd.validDests (switchRow ω u x) v).card : ℚ) := hsum_step2
    calc
      (Ω_E.card : ℚ) * (bd.ℓ a * (bd.ℓ b + 1))
        = ∑ _ω ∈ Ω_E, bd.ℓ a * (bd.ℓ b + 1) := by simp
      _ ≤ ∑ ω ∈ Ω_E, ∑ x ∈ step1 ω, ((bd.validDests (switchRow ω u x) v).card : ℚ) :=
          Finset.sum_le_sum hterm
  -- (5) Divide by ℓ_a * (ℓ_b + 1) > 0
  have hdenom_pos : 0 < bd.ℓ a * (bd.ℓ b + 1) := by
    have ha := bd.hell_pos a
    have hb := bd.hell_pos b
    positivity
  have hcard_q : (Triples.card : ℚ) ≤ (Ω₀.card : ℚ) := by exact_mod_cast hcard_le
  have hprod_le : (Ω_E.card : ℚ) * (bd.ℓ a * (bd.ℓ b + 1)) ≤ (Ω₀.card : ℚ) :=
    htriples_lb.trans hcard_q
  rw [one_div_mul_eq_div, le_div_iff₀ hdenom_pos]
  exact hprod_le

/-- Conditional avoidance bound (Eq. (8)) for every atom `E` and every subset `D` disjoint
from `closedNhd bd.atomAdj E`. -/
lemma conditional_avoidance (bd : PreparedBoard P H) (hQR : QuotaRadoContract)
    [DecidableRel bd.atomAdj] [∀ e : bd.Atom, DecidablePred (bd.atomEv e)]
    (E : bd.Atom) (D : Finset bd.Atom) (hdisj : Disjoint D (closedNhd bd.atomAdj E)) :
    ((bd.Ω_set.filter (fun ω => bd.atomEv E ω ∧ ∀ F ∈ D, ¬ bd.atomEv F ω)).card : ℚ) ≤
      bd.atomP E * ((bd.Ω_set.filter (fun ω => ∀ F ∈ D, ¬ bd.atomEv F ω)).card : ℚ) := by
  have hD_disj : ∀ F ∈ D,
      F.u ≠ E.u ∧ F.v ≠ E.u ∧ F.u ≠ E.v ∧ F.v ≠ E.v ∧
      F.a ≠ E.a ∧ F.b ≠ E.a ∧ F.a ≠ E.b ∧ F.b ≠ E.b := by
    intro F hFD
    have hnot : F ∉ closedNhd bd.atomAdj E := Finset.disjoint_left.mp hdisj hFD
    simp only [closedNhd, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
    rcases hnot with ⟨hne, hnadj⟩
    have hnot_share : ¬ (E.u = F.u ∨ E.u = F.v ∨ E.v = F.u ∨ E.v = F.v ∨
        E.a = F.a ∨ E.a = F.b ∨ E.b = F.a ∨ E.b = F.b) :=
      fun h => hnadj ⟨Ne.symm hne, h⟩
    push Not at hnot_share
    rcases hnot_share with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h7.symm, h8.symm⟩
  have hfilter_eq1 :
      bd.Ω_set.filter (fun ω => bd.atomEv E ω ∧ ∀ F ∈ D, ¬ bd.atomEv F ω) =
        (bd.Ω_set.filter (fun ω => ∀ F ∈ D, ¬ bd.atomEv F ω)).filter
          (fun ω => ω E.u = E.a ∧ ω E.v = E.b) := by
    ext ω
    simp only [Finset.mem_filter]
    unfold atomEv
    tauto
  have hfilter_eq2 :
      bd.Ω_set.filter (fun ω => bd.atomEv E ω ∧ ∀ F ∈ D, ¬ bd.atomEv F ω) =
        (bd.Ω_set.filter (fun ω => ∀ F ∈ D, ¬ bd.atomEv F ω)).filter
          (fun ω => ω E.v = E.b ∧ ω E.u = E.a) := by
    ext ω
    simp only [Finset.mem_filter]
    unfold atomEv
    tauto
  have hb1 :
      ((bd.Ω_set.filter (fun ω => bd.atomEv E ω ∧ ∀ F ∈ D, ¬ bd.atomEv F ω)).card : ℚ) ≤
        (1 / (bd.ℓ E.a * (bd.ℓ E.b + 1))) *
          ((bd.Ω_set.filter (fun ω => ∀ F ∈ D, ¬ bd.atomEv F ω)).card : ℚ) := by
    rw [hfilter_eq1]
    exact bd.ordered_two_step_switch_bound hQR E.u E.v E.hu E.hv (ne_of_lt E.hlt)
      E.a E.b D hD_disj
  have hb2 :
      ((bd.Ω_set.filter (fun ω => bd.atomEv E ω ∧ ∀ F ∈ D, ¬ bd.atomEv F ω)).card : ℚ) ≤
        (1 / (bd.ℓ E.b * (bd.ℓ E.a + 1))) *
          ((bd.Ω_set.filter (fun ω => ∀ F ∈ D, ¬ bd.atomEv F ω)).card : ℚ) := by
    rw [hfilter_eq2]
    refine bd.ordered_two_step_switch_bound hQR E.v E.u E.hv E.hu (ne_of_gt E.hlt)
      E.b E.a D ?_
    intro F hFD
    have hF := hD_disj F hFD
    exact ⟨hF.2.2.1, hF.2.2.2.1, hF.1, hF.2.1,
           hF.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2, hF.2.2.2.2.1, hF.2.2.2.2.2.1⟩
  unfold atomP
  have hnonneg : (0 : ℚ) ≤ ((bd.Ω_set.filter (fun ω => ∀ F ∈ D, ¬ bd.atomEv F ω)).card : ℚ) :=
    Nat.cast_nonneg _
  rw [min_mul_of_nonneg _ _ hnonneg]
  exact le_min hb1 hb2

end PreparedBoard

end LinearDP.GeneralDP
