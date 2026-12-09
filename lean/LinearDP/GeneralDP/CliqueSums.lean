module

public import LinearDP.GeneralDP.Switches

@[expose] public section

/-!
# Four Clique Sums and Core SEDP Theorem (Section 5)

Proves the row-clique load bound `U_R = N * d / L^2` and slot-clique load bound
`U_S = A * d / L^2` (Eq. (9)), applies `ClusterExpansionContract` to obtain a
conflict-free residual state `ω ∈ Ω_set`, and extracts a strongly equitable
`H`-coloring `f v = (ω v).1`.
-/

namespace LinearDP.GeneralDP

open LinearDP.SpecGate LinearDP.Contracts

namespace PreparedBoard

variable {P : CoreParams} {G : SimpleGraph (Fin P.n)} {H : KCover G ℕ P.k}

/-! ## Row and Slot Cliques -/

/-- The clique of all residual atoms incident to row `r₀`. -/
noncomputable def rowClique (bd : PreparedBoard P H) (r₀ : Fin P.n) : Finset bd.Atom :=
  Finset.univ.filter (fun F : bd.Atom => F.u = r₀ ∨ F.v = r₀)

/-- The clique of all residual atoms incident to slot `c₀`. -/
noncomputable def slotClique (bd : PreparedBoard P H) (c₀ : Slot ℕ P.m) : Finset bd.Atom :=
  Finset.univ.filter (fun F : bd.Atom => F.a = c₀ ∨ F.b = c₀)

lemma rowClique_isClique (bd : PreparedBoard P H) (r₀ : Fin P.n) :
    ∀ x ∈ bd.rowClique r₀, ∀ y ∈ bd.rowClique r₀, x ≠ y → bd.atomAdj x y := by
  intro x hx y hy hne
  have hx' : x.u = r₀ ∨ x.v = r₀ := (Finset.mem_filter.mp hx).2
  have hy' : y.u = r₀ ∨ y.v = r₀ := (Finset.mem_filter.mp hy).2
  refine ⟨hne, ?_⟩
  rcases hx' with hxu | hxv <;> rcases hy' with hyu | hyv
  · exact Or.inl (hxu.trans hyu.symm)
  · exact Or.inr (Or.inl (hxu.trans hyv.symm))
  · exact Or.inr (Or.inr (Or.inl (hxv.trans hyu.symm)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (hxv.trans hyv.symm))))

lemma slotClique_isClique (bd : PreparedBoard P H) (c₀ : Slot ℕ P.m) :
    ∀ x ∈ bd.slotClique c₀, ∀ y ∈ bd.slotClique c₀, x ≠ y → bd.atomAdj x y := by
  intro x hx y hy hne
  have hx' : x.a = c₀ ∨ x.b = c₀ := (Finset.mem_filter.mp hx).2
  have hy' : y.a = c₀ ∨ y.b = c₀ := (Finset.mem_filter.mp hy).2
  refine ⟨hne, ?_⟩
  rcases hx' with hxa | hxb <;> rcases hy' with hya | hyb
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hxa.trans hya.symm)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hxa.trans hyb.symm))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hxb.trans hya.symm)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hxb.trans hyb.symm)))))))

lemma closedNhd_subset_four_cliques (bd : PreparedBoard P H)
    [DecidableRel bd.atomAdj] (E : bd.Atom) :
    closedNhd bd.atomAdj E ⊆
      bd.rowClique E.u ∪ bd.rowClique E.v ∪ bd.slotClique E.a ∪ bd.slotClique E.b := by
  intro F hF
  have hmem := (Finset.mem_filter.mp hF).2
  simp only [Finset.mem_union, rowClique, slotClique, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hmem with rfl | ⟨_, hshare⟩
  · left; left; left; exact Or.inl rfl
  · rcases hshare with h | h | h | h | h | h | h | h
    · left; left; left; exact Or.inl h.symm
    · left; left; left; exact Or.inr h.symm
    · left; left; right; exact Or.inl h.symm
    · left; left; right; exact Or.inr h.symm
    · left; right; exact Or.inl h.symm
    · left; right; exact Or.inr h.symm
    · right; exact Or.inl h.symm
    · right; exact Or.inr h.symm

/-! ## Row Clique Cardinality and Weight Sum -/

lemma card_rowClique_le (bd : PreparedBoard P H) [DecidableRel G.Adj]
    (hdeg : G.maxDegree ≤ P.Δ) (r₀ : Fin P.n) :
    (bd.rowClique r₀).card ≤ P.N * P.d := by
  classical
  let targets : Finset (Σ _c : Slot ℕ P.m, Σ _w : Fin P.n, Slot ℕ P.m) :=
    (initRow P H r₀).sigma (fun c_r =>
      (G.neighborFinset r₀).sigma (fun w => edgeConflicts P H r₀ w c_r))
  let ψ : bd.Atom → (Σ _c : Slot ℕ P.m, Σ _w : Fin P.n, Slot ℕ P.m) :=
    fun F => if F.u = r₀ then ⟨F.a, F.v, F.b⟩ else ⟨F.b, F.u, F.a⟩
  have hmaps : Set.MapsTo ψ (bd.rowClique r₀ : Set bd.Atom) (targets : Set _) := by
    intro F hF
    have hinc : F.u = r₀ ∨ F.v = r₀ := (Finset.mem_filter.mp hF).2
    by_cases hu : F.u = r₀
    · simp only [ψ, hu, ↓reduceIte, targets, Finset.mem_coe, Finset.mem_sigma]
      refine ⟨(mem_rawRow.mp (hu ▸ F.haB)).1, ?_, ?_⟩
      · exact (SimpleGraph.mem_neighborFinset G r₀ F.v).mpr (hu ▸ slotBad_adj F.hbad)
      · exact mem_edgeConflicts.mpr ⟨(mem_rawRow.mp F.hbB).1, hu ▸ F.hbad⟩
    · have hv : F.v = r₀ := hinc.resolve_left hu
      simp only [ψ, hu, ↓reduceIte, targets, Finset.mem_coe, Finset.mem_sigma]
      refine ⟨(mem_rawRow.mp (hv ▸ F.hbB)).1, ?_, ?_⟩
      · exact (SimpleGraph.mem_neighborFinset G r₀ F.u).mpr (hv ▸ (slotBad_adj F.hbad).symm)
      · exact mem_edgeConflicts.mpr ⟨(mem_rawRow.mp F.haB).1, hv ▸ slotBad_symm F.hbad⟩
  have hinj : Set.InjOn ψ (bd.rowClique r₀ : Set bd.Atom) := by
    intro F₁ hF₁ F₂ hF₂ hψ
    have h1 : F₁.u = r₀ ∨ F₁.v = r₀ := (Finset.mem_filter.mp hF₁).2
    have h2 : F₂.u = r₀ ∨ F₂.v = r₀ := (Finset.mem_filter.mp hF₂).2
    by_cases hu1 : F₁.u = r₀ <;> by_cases hu2 : F₂.u = r₀
    · simp only [ψ, hu1, hu2, ↓reduceIte] at hψ
      rcases F₁ with ⟨⟨u₁, a₁, v₁, b₁⟩, hmem₁⟩
      rcases F₂ with ⟨⟨u₂, a₂, v₂, b₂⟩, hmem₂⟩
      dsimp only [Atom.u, Atom.a, Atom.v, Atom.b] at hu1 hu2 hψ
      have ha : a₁ = a₂ := congrArg Sigma.fst hψ
      have hv : v₁ = v₂ := congrArg (fun x => x.2.1) hψ
      have hb : b₁ = b₂ := congrArg (fun x => x.2.2) hψ
      exact Subtype.ext (Prod.ext (hu1.trans hu2.symm) (Prod.ext ha (Prod.ext hv hb)))
    · exfalso
      have hv2 : F₂.v = r₀ := h2.resolve_left hu2
      simp only [ψ, hu1, hu2, ↓reduceIte] at hψ
      have hmid : F₁.v = F₂.u := congrArg (fun x => x.2.1) hψ
      have hlt1 : r₀ < F₁.v := hu1 ▸ F₁.hlt
      have hlt2 : F₂.u < r₀ := hv2 ▸ F₂.hlt
      exact lt_irrefl r₀ (hlt1.trans (hmid ▸ hlt2))
    · exfalso
      have hv1 : F₁.v = r₀ := h1.resolve_left hu1
      simp only [ψ, hu1, hu2, ↓reduceIte] at hψ
      have hmid : F₁.u = F₂.v := congrArg (fun x => x.2.1) hψ
      have hlt1 : F₁.u < r₀ := hv1 ▸ F₁.hlt
      have hlt2 : r₀ < F₂.v := hu2 ▸ F₂.hlt
      exact lt_irrefl r₀ (hlt2.trans (hmid ▸ hlt1))
    · have hv1 : F₁.v = r₀ := h1.resolve_left hu1
      have hv2 : F₂.v = r₀ := h2.resolve_left hu2
      simp only [ψ, hu1, hu2, ↓reduceIte] at hψ
      rcases F₁ with ⟨⟨u₁, a₁, v₁, b₁⟩, hmem₁⟩
      rcases F₂ with ⟨⟨u₂, a₂, v₂, b₂⟩, hmem₂⟩
      dsimp only [Atom.u, Atom.a, Atom.v, Atom.b] at hv1 hv2 hψ
      have hb : b₁ = b₂ := congrArg Sigma.fst hψ
      have hu : u₁ = u₂ := congrArg (fun x => x.2.1) hψ
      have ha : a₁ = a₂ := congrArg (fun x => x.2.2) hψ
      exact Subtype.ext (Prod.ext hu (Prod.ext ha (Prod.ext (hv1.trans hv2.symm) hb)))
  have hle_targets : (bd.rowClique r₀).card ≤ targets.card :=
    Finset.card_le_card_of_injOn ψ hmaps hinj
  have htargets_le : targets.card ≤ P.N * P.d := by
    unfold targets
    rw [Finset.card_sigma]
    calc
      ∑ c_r ∈ initRow P H r₀,
          ((G.neighborFinset r₀).sigma (fun w => edgeConflicts P H r₀ w c_r)).card
        = ∑ c_r ∈ initRow P H r₀, ∑ w ∈ G.neighborFinset r₀, (edgeConflicts P H r₀ w c_r).card :=
          Finset.sum_congr rfl (fun _ _ => Finset.card_sigma _ _)
      _ ≤ ∑ _c_r ∈ initRow P H r₀, P.d := by
          refine Finset.sum_le_sum (fun c_r _ => ?_)
          exact sum_edgeConflicts_le P hdeg H (G.neighborFinset r₀) r₀ c_r
      _ = (initRow P H r₀).card * P.d := by simp
      _ = P.N * P.d := by rw [card_initRow]
  exact hle_targets.trans htargets_le

lemma sum_atomP_rowClique_le (bd : PreparedBoard P H) [DecidableRel G.Adj]
    (hdeg : G.maxDegree ≤ P.Δ) (r₀ : Fin P.n) :
    (bd.rowClique r₀).sum bd.atomP ≤ P.U_R := by
  have hterm : ∀ F ∈ bd.rowClique r₀, bd.atomP F ≤ 1 / P.L ^ 2 := by
    intro F _
    have hLpos := P.hL_pos
    have h1 : P.L ≤ bd.ℓ F.a := bd.hL_le_ell F.a
    have h2 : P.L ≤ bd.ℓ F.b + 1 := by linarith [bd.hL_le_ell F.b]
    have hprod : P.L ^ 2 ≤ bd.ℓ F.a * (bd.ℓ F.b + 1) := by nlinarith
    have hinv : 1 / (bd.ℓ F.a * (bd.ℓ F.b + 1)) ≤ 1 / P.L ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hLpos) hprod
    exact (min_le_left _ _).trans hinv
  have hcard_q : ((bd.rowClique r₀).card : ℚ) ≤ (P.N : ℚ) * (P.d : ℚ) := by
    exact_mod_cast bd.card_rowClique_le hdeg r₀
  calc
    (bd.rowClique r₀).sum bd.atomP
      ≤ ∑ _F ∈ bd.rowClique r₀, (1 / P.L ^ 2) := Finset.sum_le_sum hterm
    _ = ((bd.rowClique r₀).card : ℚ) * (1 / P.L ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((P.N : ℚ) * (P.d : ℚ)) * (1 / P.L ^ 2) :=
        mul_le_mul_of_nonneg_right hcard_q (by positivity)
    _ = P.U_R := by unfold CoreParams.U_R; ring

/-! ## Slot Clique Cardinality and Weight Sum (Eq. (9)) -/

lemma card_slotClique_le (bd : PreparedBoard P H) [DecidableRel G.Adj]
    (hdeg : G.maxDegree ≤ P.Δ) (c₀ : Slot ℕ P.m) :
    (bd.slotClique c₀).card ≤ bd.σ c₀ * P.d := by
  classical
  let suppRows : Finset (Fin P.n) := bd.V_fin.filter (fun r => c₀ ∈ bd.B r)
  let targets : Finset (Σ _r : Fin P.n, Σ _w : Fin P.n, Slot ℕ P.m) :=
    suppRows.sigma (fun r =>
      (G.neighborFinset r).sigma (fun w => edgeConflicts P H r w c₀))
  let φ : bd.Atom → (Σ _r : Fin P.n, Σ _w : Fin P.n, Slot ℕ P.m) :=
    fun F => if F.a = c₀ then ⟨F.u, F.v, F.b⟩ else ⟨F.v, F.u, F.a⟩
  have hmaps : Set.MapsTo φ (bd.slotClique c₀ : Set bd.Atom) (targets : Set _) := by
    intro F hF
    have hinc : F.a = c₀ ∨ F.b = c₀ := (Finset.mem_filter.mp hF).2
    by_cases ha : F.a = c₀
    · simp only [φ, ha, ↓reduceIte, targets, Finset.mem_coe, Finset.mem_sigma]
      refine ⟨Finset.mem_filter.mpr ⟨F.hu, ha ▸ F.haB⟩, ?_, ?_⟩
      · exact (SimpleGraph.mem_neighborFinset G F.u F.v).mpr (slotBad_adj F.hbad)
      · exact mem_edgeConflicts.mpr ⟨(mem_rawRow.mp F.hbB).1, ha ▸ F.hbad⟩
    · have hb : F.b = c₀ := hinc.resolve_left ha
      simp only [φ, ha, ↓reduceIte, targets, Finset.mem_coe, Finset.mem_sigma]
      refine ⟨Finset.mem_filter.mpr ⟨F.hv, hb ▸ F.hbB⟩, ?_, ?_⟩
      · exact (SimpleGraph.mem_neighborFinset G F.v F.u).mpr (slotBad_adj F.hbad).symm
      · exact mem_edgeConflicts.mpr ⟨(mem_rawRow.mp F.haB).1, hb ▸ slotBad_symm F.hbad⟩
  have hinj : Set.InjOn φ (bd.slotClique c₀ : Set bd.Atom) := by
    intro F₁ hF₁ F₂ hF₂ hφ
    have h1 : F₁.a = c₀ ∨ F₁.b = c₀ := (Finset.mem_filter.mp hF₁).2
    have h2 : F₂.a = c₀ ∨ F₂.b = c₀ := (Finset.mem_filter.mp hF₂).2
    by_cases ha1 : F₁.a = c₀ <;> by_cases ha2 : F₂.a = c₀
    · simp only [φ, ha1, ha2, ↓reduceIte] at hφ
      rcases F₁ with ⟨⟨u₁, a₁, v₁, b₁⟩, hmem₁⟩
      rcases F₂ with ⟨⟨u₂, a₂, v₂, b₂⟩, hmem₂⟩
      dsimp only [Atom.u, Atom.a, Atom.v, Atom.b] at ha1 ha2 hφ
      have hu : u₁ = u₂ := congrArg Sigma.fst hφ
      have hv : v₁ = v₂ := congrArg (fun x => x.2.1) hφ
      have hb : b₁ = b₂ := congrArg (fun x => x.2.2) hφ
      exact Subtype.ext (Prod.ext hu (Prod.ext (ha1.trans ha2.symm) (Prod.ext hv hb)))
    · exfalso
      simp only [φ, ha1, ha2, ↓reduceIte] at hφ
      have h12 : F₁.u = F₂.v := congrArg Sigma.fst hφ
      have h21 : F₁.v = F₂.u := congrArg (fun x => x.2.1) hφ
      exact lt_irrefl F₁.u (F₁.hlt.trans (h21 ▸ F₂.hlt.trans_eq h12.symm))
    · exfalso
      simp only [φ, ha1, ha2, ↓reduceIte] at hφ
      have h12 : F₁.v = F₂.u := congrArg Sigma.fst hφ
      have h21 : F₁.u = F₂.v := congrArg (fun x => x.2.1) hφ
      exact lt_irrefl F₂.u (F₂.hlt.trans (h21.symm ▸ F₁.hlt.trans_eq h12))
    · have hb1 : F₁.b = c₀ := h1.resolve_left ha1
      have hb2 : F₂.b = c₀ := h2.resolve_left ha2
      simp only [φ, ha1, ha2, ↓reduceIte] at hφ
      rcases F₁ with ⟨⟨u₁, a₁, v₁, b₁⟩, hmem₁⟩
      rcases F₂ with ⟨⟨u₂, a₂, v₂, b₂⟩, hmem₂⟩
      dsimp only [Atom.u, Atom.a, Atom.v, Atom.b] at hb1 hb2 hφ
      have hv : v₁ = v₂ := congrArg Sigma.fst hφ
      have hu : u₁ = u₂ := congrArg (fun x => x.2.1) hφ
      have ha : a₁ = a₂ := congrArg (fun x => x.2.2) hφ
      exact Subtype.ext (Prod.ext hu (Prod.ext ha (Prod.ext hv (hb1.trans hb2.symm))))
  have hle_targets : (bd.slotClique c₀).card ≤ targets.card :=
    Finset.card_le_card_of_injOn φ hmaps hinj
  have htargets_le : targets.card ≤ bd.σ c₀ * P.d := by
    unfold targets
    rw [Finset.card_sigma]
    calc
      ∑ r ∈ suppRows,
          ((G.neighborFinset r).sigma (fun w => edgeConflicts P H r w c₀)).card
        = ∑ r ∈ suppRows, ∑ w ∈ G.neighborFinset r, (edgeConflicts P H r w c₀).card :=
          Finset.sum_congr rfl (fun _ _ => Finset.card_sigma _ _)
      _ ≤ ∑ _r ∈ suppRows, P.d := by
          refine Finset.sum_le_sum (fun r _ => ?_)
          exact sum_edgeConflicts_le P hdeg H (G.neighborFinset r) r c₀
      _ = suppRows.card * P.d := by simp
      _ = bd.σ c₀ * P.d := rfl
  exact hle_targets.trans htargets_le

lemma sum_atomP_slotClique_le (bd : PreparedBoard P H) [DecidableRel G.Adj]
    (hdeg : G.maxDegree ≤ P.Δ) (c₀ : Slot ℕ P.m) :
    (bd.slotClique c₀).sum bd.atomP ≤ P.U_S := by
  have hLpos := P.hL_pos
  have hell_pos := bd.hell_pos c₀
  have hterm : ∀ F ∈ bd.slotClique c₀, bd.atomP F ≤ 1 / (bd.ℓ c₀ * (P.L + 1)) := by
    intro F hF
    have hinc : F.a = c₀ ∨ F.b = c₀ := (Finset.mem_filter.mp hF).2
    rcases hinc with ha | hb
    · have hprod : bd.ℓ c₀ * (P.L + 1) ≤ bd.ℓ F.a * (bd.ℓ F.b + 1) := by
        rw [ha]
        exact mul_le_mul_of_nonneg_left (by linarith [bd.hL_le_ell F.b]) (le_of_lt hell_pos)
      exact (min_le_left _ _).trans (one_div_le_one_div_of_le (by positivity) hprod)
    · have hprod : bd.ℓ c₀ * (P.L + 1) ≤ bd.ℓ F.b * (bd.ℓ F.a + 1) := by
        rw [hb]
        exact mul_le_mul_of_nonneg_left (by linarith [bd.hL_le_ell F.a]) (le_of_lt hell_pos)
      exact (min_le_right _ _).trans (one_div_le_one_div_of_le (by positivity) hprod)
  have hcard_q : ((bd.slotClique c₀).card : ℚ) ≤ (bd.σ c₀ : ℚ) * (P.d : ℚ) := by
    exact_mod_cast bd.card_slotClique_le hdeg c₀
  have hsum_step1 :
      (bd.slotClique c₀).sum bd.atomP ≤
        (bd.σ c₀ : ℚ) * (P.d : ℚ) / (bd.ℓ c₀ * (P.L + 1)) := by
    calc
      (bd.slotClique c₀).sum bd.atomP
        ≤ ∑ _F ∈ bd.slotClique c₀, (1 / (bd.ℓ c₀ * (P.L + 1))) := Finset.sum_le_sum hterm
      _ = ((bd.slotClique c₀).card : ℚ) * (1 / (bd.ℓ c₀ * (P.L + 1))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((bd.σ c₀ : ℚ) * (P.d : ℚ)) * (1 / (bd.ℓ c₀ * (P.L + 1))) :=
          mul_le_mul_of_nonneg_right hcard_q (by positivity)
      _ = (bd.σ c₀ : ℚ) * (P.d : ℚ) / (bd.ℓ c₀ * (P.L + 1)) := by ring
  -- Eq. (9): σ(c₀) * d / (ℓ_{c₀} * (L + 1)) ≤ A * d / L^2 = U_S
  have hstep2 : (bd.σ c₀ : ℚ) * (P.d : ℚ) / (bd.ℓ c₀ * (P.L + 1)) ≤ P.U_S := by
    unfold CoreParams.U_S
    rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hLpos)]
    have hσ_le := bd.hsigma_le_ell c₀
    have hL_le := bd.hL_le_ell c₀
    have hA_eq := P.hA_eq_L_add_d
    have hLA := P.hL_le_A
    have hd_nonneg : (0 : ℚ) ≤ (P.d : ℚ) := Nat.cast_nonneg _
    have h1 : (bd.σ c₀ : ℚ) * P.L ≤ bd.ℓ c₀ * (P.A + 1) := by
      have hd1 : (0 : ℚ) ≤ (P.d : ℚ) + 1 := by linarith
      nlinarith
    have h2 : (P.A + 1) * P.L ≤ P.A * (P.L + 1) := by nlinarith
    have h3 : (bd.σ c₀ : ℚ) * P.L ^ 2 ≤ P.A * (bd.ℓ c₀ * (P.L + 1)) := by nlinarith
    nlinarith
  exact hsum_step1.trans hstep2

/-- Cluster-expansion weight condition `p_E * Z(Γ⁺(E)) ≤ w_E` from the four clique bounds. -/
lemma ce_weight_bound (bd : PreparedBoard P H) [DecidableRel G.Adj]
    (hdeg : G.maxDegree ≤ P.Δ) (hload : P.LoadOk)
    (hCE : ClusterExpansionContract) [DecidableRel bd.atomAdj] (E : bd.Atom) :
    bd.atomP E * indepPoly bd.atomAdj bd.atomW (closedNhd bd.atomAdj E) ≤ bd.atomW E := by
  let K₁ := bd.rowClique E.u
  let K₂ := bd.rowClique E.v
  let K₃ := bd.slotClique E.a
  let K₄ := bd.slotClique E.b
  have hZ_le :=
    hCE.2 bd.Atom bd.atomAdj bd.atomW (closedNhd bd.atomAdj E) K₁ K₂ K₃ K₄
      (fun e => le_of_lt (bd.atomW_pos e))
      (bd.closedNhd_subset_four_cliques E)
      (bd.rowClique_isClique E.u)
      (bd.rowClique_isClique E.v)
      (bd.slotClique_isClique E.a)
      (bd.slotClique_isClique E.b)
  have hK₁ : K₁.sum bd.atomW ≤ (7 / 2 : ℚ) * P.U_R := by
    have : K₁.sum bd.atomW = (7 / 2 : ℚ) * K₁.sum bd.atomP := by
      unfold PreparedBoard.atomW
      rw [← Finset.mul_sum]
    rw [this]
    exact mul_le_mul_of_nonneg_left (bd.sum_atomP_rowClique_le hdeg E.u) (by norm_num)
  have hK₂ : K₂.sum bd.atomW ≤ (7 / 2 : ℚ) * P.U_R := by
    have : K₂.sum bd.atomW = (7 / 2 : ℚ) * K₂.sum bd.atomP := by
      unfold PreparedBoard.atomW
      rw [← Finset.mul_sum]
    rw [this]
    exact mul_le_mul_of_nonneg_left (bd.sum_atomP_rowClique_le hdeg E.v) (by norm_num)
  have hK₃ : K₃.sum bd.atomW ≤ (7 / 2 : ℚ) * P.U_S := by
    have : K₃.sum bd.atomW = (7 / 2 : ℚ) * K₃.sum bd.atomP := by
      unfold PreparedBoard.atomW
      rw [← Finset.mul_sum]
    rw [this]
    exact mul_le_mul_of_nonneg_left (bd.sum_atomP_slotClique_le hdeg E.a) (by norm_num)
  have hK₄ : K₄.sum bd.atomW ≤ (7 / 2 : ℚ) * P.U_S := by
    have : K₄.sum bd.atomW = (7 / 2 : ℚ) * K₄.sum bd.atomP := by
      unfold PreparedBoard.atomW
      rw [← Finset.mul_sum]
    rw [this]
    exact mul_le_mul_of_nonneg_left (bd.sum_atomP_slotClique_le hdeg E.b) (by norm_num)
  have hK₁_nn : 0 ≤ K₁.sum bd.atomW := Finset.sum_nonneg (fun e _ => le_of_lt (bd.atomW_pos e))
  have hK₂_nn : 0 ≤ K₂.sum bd.atomW := Finset.sum_nonneg (fun e _ => le_of_lt (bd.atomW_pos e))
  have hK₃_nn : 0 ≤ K₃.sum bd.atomW := Finset.sum_nonneg (fun e _ => le_of_lt (bd.atomW_pos e))
  have hK₄_nn : 0 ≤ K₄.sum bd.atomW := Finset.sum_nonneg (fun e _ => le_of_lt (bd.atomW_pos e))
  have hprod12 : (1 + K₁.sum bd.atomW) * (1 + K₂.sum bd.atomW) ≤ (1 + (7 / 2 : ℚ) * P.U_R) ^ 2 := by
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith [P.hUR_nonneg])
  have hprod34 : (1 + K₃.sum bd.atomW) * (1 + K₄.sum bd.atomW) ≤ (1 + (7 / 2 : ℚ) * P.U_S) ^ 2 := by
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith [P.hUS_nonneg])
  have hprod_all :
      (1 + K₁.sum bd.atomW) * (1 + K₂.sum bd.atomW) *
        (1 + K₃.sum bd.atomW) * (1 + K₄.sum bd.atomW) ≤ (7 / 2 : ℚ) := by
    have hre :
        (1 + K₁.sum bd.atomW) * (1 + K₂.sum bd.atomW) *
          (1 + K₃.sum bd.atomW) * (1 + K₄.sum bd.atomW) =
        ((1 + K₁.sum bd.atomW) * (1 + K₂.sum bd.atomW)) *
          ((1 + K₃.sum bd.atomW) * (1 + K₄.sum bd.atomW)) := by ring
    rw [hre]
    exact (mul_le_mul hprod12 hprod34
      (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)).trans hload
  have hZ_72 : indepPoly bd.atomAdj bd.atomW (closedNhd bd.atomAdj E) ≤ (7 / 2 : ℚ) :=
    hZ_le.trans hprod_all
  have hp_nn : 0 ≤ bd.atomP E := le_of_lt (bd.atomP_pos E)
  calc
    bd.atomP E * indepPoly bd.atomAdj bd.atomW (closedNhd bd.atomAdj E)
      ≤ bd.atomP E * (7 / 2 : ℚ) := mul_le_mul_of_nonneg_left hZ_72 hp_nn
    _ = bd.atomW E := by unfold PreparedBoard.atomW; ring

/-- Extracting a strongly equitable `H`-coloring from a conflict-free `ω ∈ Ω_set`. -/
lemma coloring_of_avoid_all (bd : PreparedBoard P H)
    {ω : Fin P.n → Slot ℕ P.m} (hωΩ : ω ∈ bd.Ω_set)
    (havoid : ∀ E : bd.Atom, ¬ bd.atomEv E ω) :
    ∃ f : Fin P.n → ℕ, H.IsStronglyEquitableColoring f := by
  rcases (bd.mem_Ω_set).mp hωΩ with ⟨hV, hR, hinj, hind⟩
  let f : Fin P.n → ℕ := fun v => (ω v).1
  have hf_list : ∀ v : Fin P.n, f v ∈ H.list v := by
    intro v
    by_cases hv : v ∈ bd.V_fin
    · exact (Finset.mem_product.mp (mem_rawRow.mp (hV v hv)).1).1
    · have hvR : v ∈ bd.R_fix := by simpa [PreparedBoard.V_fin] using hv
      have hinit : ω v ∈ initRow P H v := by rw [hR v hvR]; exact bd.hmem v hvR
      exact (Finset.mem_product.mp hinit).1
  have hf_nobad_lt : ∀ u v : Fin P.n, u < v → ¬ H.bad u v (f u) (f v) := by
    intro u v hlt hbad
    have hsb : slotBad P H u v (ω u) (ω v) := hbad
    by_cases hu : u ∈ bd.V_fin <;> by_cases hv : v ∈ bd.V_fin
    · have hu_init : ω u ∈ initRow P H u := (mem_rawRow.mp (hV u hu)).1
      have hv_init : ω v ∈ initRow P H v := (mem_rawRow.mp (hV v hv)).1
      have hu_U : ω u ∈ PreparedBoard.U_all P H :=
        Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, hu_init⟩
      have hv_U : ω v ∈ PreparedBoard.U_all P H :=
        Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, hv_init⟩
      have hne_slot : ω u ≠ ω v := fun h => ne_of_lt hlt (hinj h)
      have hmem_atom : (u, ω u, v, ω v) ∈ bd.atomFinset := by
        classical
        unfold PreparedBoard.atomFinset
        refine Finset.mem_filter.mpr ⟨?_, hlt, hV u hu, hV v hv, hne_slot, hsb⟩
        exact Finset.mem_product.mpr
          ⟨hu, Finset.mem_product.mpr ⟨hu_U, Finset.mem_product.mpr ⟨hv, hv_U⟩⟩⟩
      exact havoid ⟨(u, ω u, v, ω v), hmem_atom⟩ ⟨rfl, rfl⟩
    · have hvR : v ∈ bd.R_fix := by simpa [PreparedBoard.V_fin] using hv
      have hnobad := (mem_rawRow.mp (hV u hu)).2.2 v hvR
      rw [← hR v hvR] at hnobad
      exact hnobad (slotBad_symm hsb)
    · have huR : u ∈ bd.R_fix := by simpa [PreparedBoard.V_fin] using hu
      have hnobad := (mem_rawRow.mp (hV v hv)).2.2 u huR
      rw [← hR u huR] at hnobad
      exact hnobad hsb
    · have huR : u ∈ bd.R_fix := by simpa [PreparedBoard.V_fin] using hu
      have hvR : v ∈ bd.R_fix := by simpa [PreparedBoard.V_fin] using hv
      rw [hR u huR, hR v hvR] at hsb
      exact bd.hcf u huR v hvR hsb
  have hf_col : H.IsColoring f := by
    refine ⟨hf_list, ?_⟩
    intro u v hadj hbad
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · exact hf_nobad_lt u v hlt hbad
    · exact G.ne_of_adj hadj rfl
    · exact hf_nobad_lt v u hgt (H.bad_symm hbad)
  have hclass_sub : ∀ c : ℕ, (KCover.colorClass f c).image ω ⊆ colorGroup P.m c := by
    intro c x hx
    rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
    have hfv : (ω v).1 = c := (Finset.mem_filter.mp hv).2
    unfold colorGroup
    exact Finset.mem_image.mpr ⟨(ω v).2, Finset.mem_univ _, Prod.ext hfv.symm rfl⟩
  have hf_eq : H.IsEquitableColoring f := by
    refine ⟨hf_col, ?_⟩
    intro c
    have hcard_fin : Fintype.card (Fin P.n) = P.n := Fintype.card_fin P.n
    rw [hcard_fin]
    change (KCover.colorClass f c).card ≤ P.m
    rw [← Finset.card_image_of_injective (KCover.colorClass f c) hinj]
    exact (Finset.card_le_card (hclass_sub c)).trans (le_of_eq (card_colorGroup P.m c))
  refine ⟨f, hf_eq, ?_⟩
  have hcard_fin : Fintype.card (Fin P.n) = P.n := Fintype.card_fin P.n
  rw [hcard_fin]
  change (KCover.fullColors P.k f).card ≤ P.r
  have hfull_sub : KCover.fullColors P.k f ⊆ fullGroups P.m (Finset.univ.image ω) := by
    intro c hc
    have hc_img : c ∈ Finset.univ.image f := (Finset.mem_filter.mp hc).1
    have hc_card : (KCover.colorClass f c).card = P.m := by
      have h := (Finset.mem_filter.mp hc).2
      simpa [hcard_fin, CoreParams.m] using h
    have hsub_eq : (KCover.colorClass f c).image ω = colorGroup P.m c := by
      apply Finset.eq_of_subset_of_card_le (hclass_sub c)
      rw [Finset.card_image_of_injective _ hinj, hc_card, card_colorGroup]
    unfold fullGroups
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rcases Finset.mem_image.mp hc_img with ⟨v, _, rfl⟩
      exact Finset.mem_image.mpr ⟨ω v, Finset.mem_image_of_mem ω (Finset.mem_univ v), rfl⟩
    · rw [← hsub_eq]
      exact Finset.image_subset_image (Finset.subset_univ _)
  exact (Finset.card_le_card hfull_sub).trans hind

/-- Decidable-instance-independent wrapper around `conditional_avoidance` for fast unification
with `ClusterExpansionContract`. -/
lemma conditional_avoidance_any_dec (bd : PreparedBoard P H) (hQR : QuotaRadoContract)
    [DecidableRel bd.atomAdj] [∀ e : bd.Atom, DecidablePred (bd.atomEv e)]
    (E : bd.Atom) (D : Finset bd.Atom) (hdisj : Disjoint D (closedNhd bd.atomAdj E))
    (dp1 : DecidablePred (fun ω => bd.atomEv E ω ∧ ∀ j ∈ D, ¬ bd.atomEv j ω))
    (dp2 : DecidablePred (fun ω => ∀ j ∈ D, ¬ bd.atomEv j ω)) :
    ((@Finset.filter _ (fun ω => bd.atomEv E ω ∧ ∀ j ∈ D, ¬ bd.atomEv j ω) dp1 bd.Ω_set).card : ℚ) ≤
      bd.atomP E *
        ((@Finset.filter _ (fun ω => ∀ j ∈ D, ¬ bd.atomEv j ω) dp2 bd.Ω_set).card : ℚ) := by
  have h := bd.conditional_avoidance hQR E D hdisj
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · congr 2; ext ω; simp only [Finset.mem_filter]
  · congr 3; ext ω; simp only [Finset.mem_filter]

end PreparedBoard

/-! ## Core SEDP Theorem (Sections 3–5 Combined) -/

/-- Core SEDP theorem: under `CoreParams` and `P.LoadOk`, every graph on `Fin P.n` of
maximum degree `≤ P.Δ` is strongly equitable DP `P.k`-colorable. -/
theorem core_sedp_theorem (P : CoreParams) (hload : P.LoadOk)
    {G : SimpleGraph (Fin P.n)} [DecidableRel G.Adj] (hdeg : G.maxDegree ≤ P.Δ)
    (H : KCover G ℕ P.k)
    (hQR : QuotaRadoContract) (hCE : ClusterExpansionContract) :
    ∃ f : Fin P.n → ℕ, H.IsStronglyEquitableColoring f := by
  obtain ⟨bd⟩ := prepareBoard P hdeg H hQR
  have : DecidableRel bd.atomAdj := Classical.decRel _
  have : ∀ e : bd.Atom, DecidablePred (bd.atomEv e) := fun _ => Classical.decPred _
  obtain ⟨ω, hωΩ, havoid⟩ :=
    hCE.1 (Fin P.n → Slot ℕ P.m) bd.Atom bd.Ω_set bd.atomAdj bd.atomEv bd.atomP bd.atomW
      bd.Ω_set_nonempty bd.atomAdj_irrefl (fun _ _ h => bd.atomAdj_symm h)
      (fun e => le_of_lt (bd.atomP_pos e)) bd.atomW_pos
      (fun E D hdisj => bd.conditional_avoidance_any_dec hQR E D hdisj _ _)
      (fun E => bd.ce_weight_bound hdeg hload hCE E)
  exact bd.coloring_of_avoid_all hωΩ havoid

end LinearDP.GeneralDP
