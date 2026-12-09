module

public import LinearDP.GeneralDP.Params

@[expose] public section

/-!
# Board Preparation and Residual Feasibility (Section 3)

Implements the two-phase board preparation for general DP-coloring:
- Phase 1: greedily fix nonloop slots of positive support `< A + 1` up to `T = ⌈2A⌉` steps,
  maintaining the exact deletion partition `|rawRow v| + |colDel v| + |conflictDel v| = N`
  and the summed column-loss bound `∑ |colDel v| < t * A`.
- Case H (`t < T`): verify Rado's criterion using `hQR` (Eq. (2)) directly.
- Case U (`t = T`): fix the `b ≤ ⌊2A⌋` exceptional rows with `2 * |colDel v| > T`,
  establish the surplus `|rawRow v| ≥ h + s + L` (Eq. (5)), and verify Rado's criterion.
-/

namespace LinearDP.GeneralDP

open LinearDP.SpecGate LinearDP.Contracts

/-! ## Raw Board, Conflict Deletions, Column Deletions, and Support -/

/-- Initial `N`-slot row for vertex `v`: all `m` copies of every color in `H.list v`. -/
def initRow (P : CoreParams) {G : SimpleGraph (Fin P.n)} (H : KCover G ℕ P.k)
    (v : Fin P.n) : Finset (Slot ℕ P.m) :=
  (H.list v) ×ˢ (Finset.univ : Finset (Fin P.m))

/-- Slot-level conflict induced by `H.bad` on true colors. -/
def slotBad (P : CoreParams) {G : SimpleGraph (Fin P.n)} (H : KCover G ℕ P.k)
    (u v : Fin P.n) (a b : Slot ℕ P.m) : Prop :=
  H.bad u v a.1 b.1

lemma card_initRow (P : CoreParams) {G : SimpleGraph (Fin P.n)} (H : KCover G ℕ P.k)
    (v : Fin P.n) : (initRow P H v).card = P.N := by
  unfold initRow CoreParams.N
  rw [Finset.card_product, H.list_card v, Finset.card_fin, Nat.mul_comm]

lemma slotBad_symm {P : CoreParams} {G : SimpleGraph (Fin P.n)} {H : KCover G ℕ P.k}
    {u v : Fin P.n} {a b : Slot ℕ P.m} (h : slotBad P H u v a b) :
    slotBad P H v u b a :=
  H.bad_symm h

lemma slotBad_adj {P : CoreParams} {G : SimpleGraph (Fin P.n)} {H : KCover G ℕ P.k}
    {u v : Fin P.n} {a b : Slot ℕ P.m} (h : slotBad P H u v a b) :
    G.Adj u v :=
  H.bad_adj h

lemma card_colorGroup (m : ℕ) (c : ℕ) : (colorGroup m c).card = m := by
  unfold colorGroup
  rw [Finset.card_image_of_injective]
  · exact Finset.card_fin m
  · intro j₁ j₂ h
    exact congrArg Prod.snd h

/-- Clean `Prop`-filtered conflict set in row `v` against a single cell `(u, a)`. -/
noncomputable def edgeConflicts (P : CoreParams) {G : SimpleGraph (Fin P.n)} (H : KCover G ℕ P.k)
    (u v : Fin P.n) (a : Slot ℕ P.m) : Finset (Slot ℕ P.m) := by
  classical
  exact (initRow P H v).filter (fun b => slotBad P H u v a b)

lemma mem_edgeConflicts {P : CoreParams} {G : SimpleGraph (Fin P.n)} {H : KCover G ℕ P.k}
    {u v : Fin P.n} {a b : Slot ℕ P.m} :
    b ∈ edgeConflicts P H u v a ↔ b ∈ initRow P H v ∧ slotBad P H u v a b := by
  classical
  unfold edgeConflicts
  simp

lemma card_edgeConflicts_le (P : CoreParams) {G : SimpleGraph (Fin P.n)} (H : KCover G ℕ P.k)
    (u v : Fin P.n) (a : Slot ℕ P.m) :
    (edgeConflicts P H u v a).card ≤ P.m := by
  classical
  by_cases hne : (edgeConflicts P H u v a).Nonempty
  · obtain ⟨b₀, hb₀⟩ := hne
    have hbad₀ : slotBad P H u v a b₀ := (mem_edgeConflicts.mp hb₀).2
    have hsub : edgeConflicts P H u v a ⊆ colorGroup P.m b₀.1 := by
      intro b hb
      have hbad : slotBad P H u v a b := (mem_edgeConflicts.mp hb).2
      have heq1 : b.1 = b₀.1 := H.bad_right_unique hbad hbad₀
      unfold colorGroup
      exact Finset.mem_image.mpr ⟨b.2, Finset.mem_univ _, Prod.ext heq1.symm rfl⟩
    exact (Finset.card_le_card hsub).trans (le_of_eq (card_colorGroup P.m b₀.1))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

lemma edgeConflicts_eq_empty_of_not_adj {P : CoreParams} {G : SimpleGraph (Fin P.n)}
    {H : KCover G ℕ P.k} {u v : Fin P.n} {a : Slot ℕ P.m} (hnadj : ¬ G.Adj u v) :
    edgeConflicts P H u v a = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro b hb
  exact hnadj (slotBad_adj (mem_edgeConflicts.mp hb).2)

/-- Cells in row `v` forbidden by edge conflicts with fixed rows `R_fix`. -/
noncomputable def conflictDel (P : CoreParams) {G : SimpleGraph (Fin P.n)} (H : KCover G ℕ P.k)
    (R_fix : Finset (Fin P.n)) (p_fix : Fin P.n → Slot ℕ P.m) (v : Fin P.n) :
    Finset (Slot ℕ P.m) := by
  classical
  exact (initRow P H v).filter (fun c => ∃ u ∈ R_fix, slotBad P H u v (p_fix u) c)

/-- Cells in row `v` deleted by column reuse (used in `R_fix.image p_fix`, not edge-conflicting). -/
noncomputable def colDel (P : CoreParams) {G : SimpleGraph (Fin P.n)} (H : KCover G ℕ P.k)
    (R_fix : Finset (Fin P.n)) (p_fix : Fin P.n → Slot ℕ P.m) (v : Fin P.n) :
    Finset (Slot ℕ P.m) := by
  classical
  exact (initRow P H v).filter
    (fun c => c ∈ R_fix.image p_fix ∧ ∀ u ∈ R_fix, ¬ slotBad P H u v (p_fix u) c)

/-- Surviving raw board row `B(v)` after fixing `(R_fix, p_fix)`. -/
noncomputable def rawRow (P : CoreParams) {G : SimpleGraph (Fin P.n)} (H : KCover G ℕ P.k)
    (R_fix : Finset (Fin P.n)) (p_fix : Fin P.n → Slot ℕ P.m) (v : Fin P.n) :
    Finset (Slot ℕ P.m) := by
  classical
  exact (initRow P H v).filter
    (fun c => c ∉ R_fix.image p_fix ∧ ∀ u ∈ R_fix, ¬ slotBad P H u v (p_fix u) c)

/-- Support `σ(c)` of a slot `c` on remaining rows `Finset.univ \ R_fix`. -/
noncomputable def supp (P : CoreParams) {G : SimpleGraph (Fin P.n)} (H : KCover G ℕ P.k)
    (R_fix : Finset (Fin P.n)) (p_fix : Fin P.n → Slot ℕ P.m) (c : Slot ℕ P.m) : ℕ := by
  classical
  exact ((Finset.univ \ R_fix).filter (fun v => c ∈ rawRow P H R_fix p_fix v)).card

lemma mem_conflictDel {P : CoreParams} {G : SimpleGraph (Fin P.n)} {H : KCover G ℕ P.k}
    {R_fix : Finset (Fin P.n)} {p_fix : Fin P.n → Slot ℕ P.m} {v : Fin P.n} {c : Slot ℕ P.m} :
    c ∈ conflictDel P H R_fix p_fix v ↔
      c ∈ initRow P H v ∧ ∃ u ∈ R_fix, slotBad P H u v (p_fix u) c := by
  classical
  unfold conflictDel
  simp

lemma mem_colDel {P : CoreParams} {G : SimpleGraph (Fin P.n)} {H : KCover G ℕ P.k}
    {R_fix : Finset (Fin P.n)} {p_fix : Fin P.n → Slot ℕ P.m} {v : Fin P.n} {c : Slot ℕ P.m} :
    c ∈ colDel P H R_fix p_fix v ↔
      c ∈ initRow P H v ∧ c ∈ R_fix.image p_fix ∧
        ∀ u ∈ R_fix, ¬ slotBad P H u v (p_fix u) c := by
  classical
  unfold colDel
  simp

lemma mem_rawRow {P : CoreParams} {G : SimpleGraph (Fin P.n)} {H : KCover G ℕ P.k}
    {R_fix : Finset (Fin P.n)} {p_fix : Fin P.n → Slot ℕ P.m} {v : Fin P.n} {c : Slot ℕ P.m} :
    c ∈ rawRow P H R_fix p_fix v ↔
      c ∈ initRow P H v ∧ c ∉ R_fix.image p_fix ∧
        ∀ u ∈ R_fix, ¬ slotBad P H u v (p_fix u) c := by
  classical
  unfold rawRow
  simp

lemma disjoint_image_rawRow (P : CoreParams) {G : SimpleGraph (Fin P.n)} (H : KCover G ℕ P.k)
    (R_fix : Finset (Fin P.n)) (p_fix : Fin P.n → Slot ℕ P.m) (v : Fin P.n) :
    Disjoint (R_fix.image p_fix) (rawRow P H R_fix p_fix v) := by
  rw [Finset.disjoint_left]
  intro c hc hraw
  exact (mem_rawRow.mp hraw).2.1 hc

/-- Exact 3-way partition of `initRow P H v` into `rawRow`, `colDel`, and `conflictDel`. -/
lemma card_rawRow_add_colDel_add_conflictDel (P : CoreParams) {G : SimpleGraph (Fin P.n)}
    (H : KCover G ℕ P.k) (R_fix : Finset (Fin P.n)) (p_fix : Fin P.n → Slot ℕ P.m)
    (v : Fin P.n) :
    (rawRow P H R_fix p_fix v).card + (colDel P H R_fix p_fix v).card +
      (conflictDel P H R_fix p_fix v).card = P.N := by
  have hd1 : Disjoint (rawRow P H R_fix p_fix v) (colDel P H R_fix p_fix v) := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    exact (mem_rawRow.mp h1).2.1 (mem_colDel.mp h2).2.1
  have hd2 : Disjoint (rawRow P H R_fix p_fix v ∪ colDel P H R_fix p_fix v)
      (conflictDel P H R_fix p_fix v) := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    rcases (mem_conflictDel.mp h2).2 with ⟨u, hu, hbad⟩
    rcases Finset.mem_union.mp h1 with hraw | hcol
    · exact (mem_rawRow.mp hraw).2.2 u hu hbad
    · exact (mem_colDel.mp hcol).2.2 u hu hbad
  have hunion :
      (rawRow P H R_fix p_fix v ∪ colDel P H R_fix p_fix v) ∪ conflictDel P H R_fix p_fix v =
        initRow P H v := by
    ext c
    simp only [Finset.mem_union, mem_rawRow, mem_colDel, mem_conflictDel]
    by_cases hmem : c ∈ initRow P H v
    · by_cases hbad : ∃ u ∈ R_fix, slotBad P H u v (p_fix u) c
      · simp [hmem, hbad]
      · push Not at hbad
        by_cases hp : c ∈ R_fix.image p_fix
        · simp [hmem, hp]; exact Or.inl hbad
        · simp [hmem, hp]; exact Or.inl hbad
    · simp [hmem]
  rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, hunion,
    card_initRow]

lemma card_colDel_le (P : CoreParams) {G : SimpleGraph (Fin P.n)} (H : KCover G ℕ P.k)
    (R_fix : Finset (Fin P.n)) (p_fix : Fin P.n → Slot ℕ P.m) (v : Fin P.n) :
    (colDel P H R_fix p_fix v).card ≤ R_fix.card := by
  have hsub : colDel P H R_fix p_fix v ⊆ R_fix.image p_fix := fun c hc => (mem_colDel.mp hc).2.1
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

lemma card_conflictDel_le (P : CoreParams) {G : SimpleGraph (Fin P.n)} [DecidableRel G.Adj]
    (hdeg : G.maxDegree ≤ P.Δ) (H : KCover G ℕ P.k)
    (R_fix : Finset (Fin P.n)) (p_fix : Fin P.n → Slot ℕ P.m) (v : Fin P.n) :
    (conflictDel P H R_fix p_fix v).card ≤ P.d := by
  have hsub :
      conflictDel P H R_fix p_fix v ⊆
        (G.neighborFinset v).biUnion (fun u => edgeConflicts P H u v (p_fix u)) := by
    intro c hc
    rcases mem_conflictDel.mp hc with ⟨hinit, u, _, hbad⟩
    refine Finset.mem_biUnion.mpr ⟨u, ?_, mem_edgeConflicts.mpr ⟨hinit, hbad⟩⟩
    exact (SimpleGraph.mem_neighborFinset G v u).mpr (slotBad_adj hbad).symm
  calc
    (conflictDel P H R_fix p_fix v).card
      ≤ ((G.neighborFinset v).biUnion (fun u => edgeConflicts P H u v (p_fix u))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ u ∈ G.neighborFinset v, (edgeConflicts P H u v (p_fix u)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ G.neighborFinset v, P.m :=
        Finset.sum_le_sum (fun u _ => card_edgeConflicts_le P H u v (p_fix u))
    _ = (G.neighborFinset v).card * P.m := by simp
    _ = G.degree v * P.m := by rw [G.card_neighborFinset_eq_degree v]
    _ ≤ P.Δ * P.m := Nat.mul_le_mul_right P.m ((G.degree_le_maxDegree v).trans hdeg)
    _ = P.d := by unfold CoreParams.d; rw [Nat.mul_comm]

lemma sum_edgeConflicts_le (P : CoreParams) {G : SimpleGraph (Fin P.n)} [DecidableRel G.Adj]
    (hdeg : G.maxDegree ≤ P.Δ) (H : KCover G ℕ P.k)
    (V_rem : Finset (Fin P.n)) (u : Fin P.n) (a : Slot ℕ P.m) :
    ∑ v ∈ V_rem, (edgeConflicts P H u v a).card ≤ P.d := by
  calc
    ∑ v ∈ V_rem, (edgeConflicts P H u v a).card
      ≤ ∑ v : Fin P.n, (edgeConflicts P H u v a).card :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = ∑ v ∈ G.neighborFinset u, (edgeConflicts P H u v a).card := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro v _ hv
        have hnadj : ¬ G.Adj u v := by
          simpa [SimpleGraph.mem_neighborFinset] using hv
        simp [edgeConflicts_eq_empty_of_not_adj hnadj]
    _ ≤ ∑ _v ∈ G.neighborFinset u, P.m :=
        Finset.sum_le_sum (fun v _ => card_edgeConflicts_le P H u v a)
    _ = G.degree u * P.m := by simp [G.card_neighborFinset_eq_degree u]
    _ ≤ P.Δ * P.m := Nat.mul_le_mul_right P.m ((G.degree_le_maxDegree u).trans hdeg)
    _ = P.d := by unfold CoreParams.d; rw [Nat.mul_comm]

lemma sum_conflictDel_le (P : CoreParams) {G : SimpleGraph (Fin P.n)} [DecidableRel G.Adj]
    (hdeg : G.maxDegree ≤ P.Δ) (H : KCover G ℕ P.k)
    (R_fix V_rem : Finset (Fin P.n)) (p_fix : Fin P.n → Slot ℕ P.m) :
    ∑ v ∈ V_rem, (conflictDel P H R_fix p_fix v).card ≤ R_fix.card * P.d := by
  have hrow : ∀ v : Fin P.n,
      (conflictDel P H R_fix p_fix v).card ≤
        ∑ u ∈ R_fix, (edgeConflicts P H u v (p_fix u)).card := by
    intro v
    have hsub :
        conflictDel P H R_fix p_fix v ⊆
          R_fix.biUnion (fun u => edgeConflicts P H u v (p_fix u)) := by
      intro c hc
      rcases mem_conflictDel.mp hc with ⟨hinit, u, hu, hbad⟩
      exact Finset.mem_biUnion.mpr ⟨u, hu, mem_edgeConflicts.mpr ⟨hinit, hbad⟩⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc
    ∑ v ∈ V_rem, (conflictDel P H R_fix p_fix v).card
      ≤ ∑ v ∈ V_rem, ∑ u ∈ R_fix, (edgeConflicts P H u v (p_fix u)).card :=
        Finset.sum_le_sum (fun v _ => hrow v)
    _ = ∑ u ∈ R_fix, ∑ v ∈ V_rem, (edgeConflicts P H u v (p_fix u)).card :=
        Finset.sum_comm
    _ ≤ ∑ _u ∈ R_fix, P.d :=
        Finset.sum_le_sum (fun u _ => sum_edgeConflicts_le P hdeg H V_rem u (p_fix u))
    _ = R_fix.card * P.d := by simp

lemma card_rawRow_ge (P : CoreParams) {G : SimpleGraph (Fin P.n)} [DecidableRel G.Adj]
    (hdeg : G.maxDegree ≤ P.Δ) (H : KCover G ℕ P.k)
    (R_fix : Finset (Fin P.n)) (p_fix : Fin P.n → Slot ℕ P.m) (v : Fin P.n) :
    P.N ≤ (rawRow P H R_fix p_fix v).card + R_fix.card + P.d := by
  have hpart := card_rawRow_add_colDel_add_conflictDel P H R_fix p_fix v
  have hcol := card_colDel_le P H R_fix p_fix v
  have hconf := card_conflictDel_le P hdeg H R_fix p_fix v
  omega

/-! ## Phase 1: Greedy Low-Support Fixing (`t ≤ T`) -/

/-- State maintained during Phase 1 greedy fixing (`t ≤ T` fixed rows). -/
structure Phase1State (P : CoreParams) {G : SimpleGraph (Fin P.n)} (H : KCover G ℕ P.k) where
  R_fix : Finset (Fin P.n)
  p_fix : Fin P.n → Slot ℕ P.m
  hcard_le : R_fix.card ≤ P.T
  hinj : Set.InjOn p_fix (R_fix : Set (Fin P.n))
  hindep : QuotaIndep P.m P.r (R_fix.image p_fix)
  hmem : ∀ u ∈ R_fix, p_fix u ∈ initRow P H u
  hcf : ∀ u ∈ R_fix, ∀ v ∈ R_fix, ¬ slotBad P H u v (p_fix u) (p_fix v)
  hcol_sum :
    ((∑ v ∈ Finset.univ \ R_fix, (colDel P H R_fix p_fix v).card : ℕ) : ℚ) ≤
      (R_fix.card : ℚ) * P.A
  hcol_sum_strict :
    R_fix.Nonempty →
    ((∑ v ∈ Finset.univ \ R_fix, (colDel P H R_fix p_fix v).card : ℕ) : ℚ) <
      (R_fix.card : ℚ) * P.A

def phase1_init (P : CoreParams) {G : SimpleGraph (Fin P.n)} (H : KCover G ℕ P.k)
    (hQR : QuotaRadoContract) : Phase1State P H := by
  refine
    { R_fix := ∅
      p_fix := fun _ => (0, ⟨0, P.hm_pos⟩)
      hcard_le := Nat.zero_le _
      hinj := by simp
      hindep := by simpa using hQR.1 P.m P.r
      hmem := by simp
      hcf := by simp
      hcol_sum := ?_
      hcol_sum_strict := by simp }
  have hzero : ∀ v : Fin P.n, (colDel P H ∅ (fun _ => (0, ⟨0, P.hm_pos⟩)) v).card = 0 := by
    intro v
    have hle := card_colDel_le P H ∅ (fun _ => (0, ⟨0, P.hm_pos⟩)) v
    simp at hle
    simp [hle]
  simp [hzero]

/-- One greedy Phase-1 step fixing `(u₀, c₀)` with `σ(c₀) < A + 1`. -/
noncomputable def phase1_step {P : CoreParams} {G : SimpleGraph (Fin P.n)} {H : KCover G ℕ P.k}
    (st : Phase1State P H) (hlt : st.R_fix.card < P.T)
    (u₀ : Fin P.n) (hu₀ : u₀ ∈ Finset.univ \ st.R_fix)
    (c₀ : Slot ℕ P.m) (hc₀_raw : c₀ ∈ rawRow P H st.R_fix st.p_fix u₀)
    (hc₀_indep : QuotaIndep P.m P.r (insert c₀ (st.R_fix.image st.p_fix)))
    (hc₀_supp : (supp P H st.R_fix st.p_fix c₀ : ℚ) < P.A + 1) :
    Phase1State P H := by
  classical
  have hu₀_not : u₀ ∉ st.R_fix := (Finset.mem_sdiff.mp hu₀).2
  let R' : Finset (Fin P.n) := insert u₀ st.R_fix
  let p' : Fin P.n → Slot ℕ P.m := Function.update st.p_fix u₀ c₀
  have hp'_eq : ∀ w ∈ st.R_fix, p' w = st.p_fix w := by
    intro w hw
    have hwu : w ≠ u₀ := fun h => hu₀_not (h ▸ hw)
    simp [p', hwu]
  have himg' : R'.image p' = insert c₀ (st.R_fix.image st.p_fix) := by
    ext c
    simp only [R', Finset.mem_image, Finset.mem_insert]
    constructor
    · rintro ⟨w, rfl | hw, rfl⟩
      · left; simp [p']
      · right; exact ⟨w, hw, (hp'_eq w hw).symm⟩
    · rintro (rfl | ⟨w, hw, rfl⟩)
      · exact ⟨u₀, Or.inl rfl, by simp [p']⟩
      · exact ⟨w, Or.inr hw, hp'_eq w hw⟩
  have hcard' : R'.card = st.R_fix.card + 1 := Finset.card_insert_of_notMem hu₀_not
  have hc₀_notP : c₀ ∉ st.R_fix.image st.p_fix := (mem_rawRow.mp hc₀_raw).2.1
  have hinj' : Set.InjOn p' (R' : Set (Fin P.n)) := by
    intro x hx y hy hxy
    simp only [R', Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · exfalso
      rw [hp'_eq y hy] at hxy
      simp only [p', Function.update_self] at hxy
      exact hc₀_notP (Finset.mem_image.mpr ⟨y, hy, hxy.symm⟩)
    · exfalso
      rw [hp'_eq x hx] at hxy
      simp only [p', Function.update_self] at hxy
      exact hc₀_notP (Finset.mem_image.mpr ⟨x, hx, hxy⟩)
    · rw [hp'_eq x hx, hp'_eq y hy] at hxy
      exact st.hinj hx hy hxy
  have hmem' : ∀ u ∈ R', p' u ∈ initRow P H u := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · simpa [p'] using (mem_rawRow.mp hc₀_raw).1
    · rw [hp'_eq u hu]
      exact st.hmem u hu
  have hcf' : ∀ u ∈ R', ∀ v ∈ R', ¬ slotBad P H u v (p' u) (p' v) := by
    intro u hu v hv hbad
    rcases Finset.mem_insert.mp hu with rfl | hu' <;>
      rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact G.ne_of_adj (slotBad_adj hbad) rfl
    · rw [hp'_eq v hv'] at hbad
      simp only [p', Function.update_self] at hbad
      exact (mem_rawRow.mp hc₀_raw).2.2 v hv' (slotBad_symm hbad)
    · rw [hp'_eq u hu'] at hbad
      simp only [p', Function.update_self] at hbad
      exact (mem_rawRow.mp hc₀_raw).2.2 u hu' hbad
    · rw [hp'_eq u hu', hp'_eq v hv'] at hbad
      exact st.hcf u hu' v hv' hbad
  -- Bound the new summed column deletions
  have hV'_eq : Finset.univ \ R' = (Finset.univ \ st.R_fix).erase u₀ := by
    ext v
    simp [R']
  have hstep_v : ∀ v ∈ Finset.univ \ R',
      (colDel P H R' p' v).card ≤
        (colDel P H st.R_fix st.p_fix v).card +
          (if c₀ ∈ rawRow P H st.R_fix st.p_fix v then 1 else 0) := by
    intro v hv
    have hsub :
        colDel P H R' p' v ⊆
          colDel P H st.R_fix st.p_fix v ∪
            (if c₀ ∈ rawRow P H st.R_fix st.p_fix v then {c₀} else ∅) := by
      intro c hc
      rcases mem_colDel.mp hc with ⟨hinit, hmemP', hnobad'⟩
      rw [himg'] at hmemP'
      have hnobad : ∀ u ∈ st.R_fix, ¬ slotBad P H u v (st.p_fix u) c := by
        intro u hu
        rw [← hp'_eq u hu]
        exact hnobad' u (Finset.mem_insert_of_mem hu)
      rcases Finset.mem_insert.mp hmemP' with rfl | hmemP
      · apply Finset.mem_union_right
        have hc_raw : c ∈ rawRow P H st.R_fix st.p_fix v :=
          mem_rawRow.mpr ⟨hinit, hc₀_notP, hnobad⟩
        simp [hc_raw]
      · apply Finset.mem_union_left
        exact mem_colDel.mpr ⟨hinit, hmemP, hnobad⟩
    have hcard_le := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    split_ifs with hcond
    · simpa [hcond] using hcard_le
    · simpa [hcond] using hcard_le
  have hsum_le :
      ∑ v ∈ Finset.univ \ R', (colDel P H R' p' v).card ≤
        (∑ v ∈ Finset.univ \ st.R_fix, (colDel P H st.R_fix st.p_fix v).card) +
          (supp P H st.R_fix st.p_fix c₀ - 1) := by
    have h1 :
        ∑ v ∈ Finset.univ \ R', (colDel P H R' p' v).card ≤
          (∑ v ∈ Finset.univ \ R', (colDel P H st.R_fix st.p_fix v).card) +
            ∑ v ∈ Finset.univ \ R', (if c₀ ∈ rawRow P H st.R_fix st.p_fix v then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum hstep_v
    have h2 :
        ∑ v ∈ Finset.univ \ R', (colDel P H st.R_fix st.p_fix v).card ≤
          ∑ v ∈ Finset.univ \ st.R_fix, (colDel P H st.R_fix st.p_fix v).card := by
      rw [hV'_eq]
      exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    have h3 :
        ∑ v ∈ Finset.univ \ R', (if c₀ ∈ rawRow P H st.R_fix st.p_fix v then 1 else 0) =
          supp P H st.R_fix st.p_fix c₀ - 1 := by
      rw [Finset.sum_boole, Nat.cast_id, hV'_eq]
      have hfilt :
          ((Finset.univ \ st.R_fix).erase u₀).filter (fun v => c₀ ∈ rawRow P H st.R_fix st.p_fix v) =
            ((Finset.univ \ st.R_fix).filter (fun v => c₀ ∈ rawRow P H st.R_fix st.p_fix v)).erase u₀ := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and]
        tauto
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hu₀, hc₀_raw⟩)]
      rfl
    omega
  have hsupp_pos : 1 ≤ supp P H st.R_fix st.p_fix c₀ := by
    unfold supp
    exact Finset.card_pos.mpr ⟨u₀, Finset.mem_filter.mpr ⟨hu₀, hc₀_raw⟩⟩
  have hsupp_pred_lt : ((supp P H st.R_fix st.p_fix c₀ - 1 : ℕ) : ℚ) < P.A := by
    have hsub : (supp P H st.R_fix st.p_fix c₀ - 1 : ℕ) + 1 = supp P H st.R_fix st.p_fix c₀ := by
      omega
    have hsub_q :
        ((supp P H st.R_fix st.p_fix c₀ - 1 : ℕ) : ℚ) + 1 =
          (supp P H st.R_fix st.p_fix c₀ : ℚ) := by
      exact_mod_cast hsub
    linarith
  have hstrict' :
      ((∑ v ∈ Finset.univ \ R', (colDel P H R' p' v).card : ℕ) : ℚ) < (R'.card : ℚ) * P.A := by
    have hsum_q :
        ((∑ v ∈ Finset.univ \ R', (colDel P H R' p' v).card : ℕ) : ℚ) ≤
          ((∑ v ∈ Finset.univ \ st.R_fix, (colDel P H st.R_fix st.p_fix v).card : ℕ) : ℚ) +
            ((supp P H st.R_fix st.p_fix c₀ - 1 : ℕ) : ℚ) := by
      exact_mod_cast hsum_le
    have hcard_q : (R'.card : ℚ) = (st.R_fix.card : ℚ) + 1 := by exact_mod_cast hcard'
    rw [hcard_q]
    linarith [st.hcol_sum]
  exact
    { R_fix := R'
      p_fix := p'
      hcard_le := by omega
      hinj := hinj'
      hindep := by rw [himg']; exact hc₀_indep
      hmem := hmem'
      hcf := hcf'
      hcol_sum := le_of_lt hstrict'
      hcol_sum_strict := fun _ => hstrict' }

/-- Run Phase 1 greedily until either `|R_fix| = T` (Case U) or no positive-support nonloop
has support `< A + 1` (Case H). -/
lemma phase1_run (P : CoreParams) {G : SimpleGraph (Fin P.n)} (H : KCover G ℕ P.k)
    (hQR : QuotaRadoContract) :
    ∃ st : Phase1State P H,
      st.R_fix.card = P.T ∨
      (st.R_fix.card < P.T ∧
        ∀ a : Slot ℕ P.m, 0 < supp P H st.R_fix st.p_fix a →
          QuotaIndep P.m P.r (insert a (st.R_fix.image st.p_fix)) →
          P.A + 1 ≤ (supp P H st.R_fix st.p_fix a : ℚ)) := by
  classical
  have hrec : ∀ fuel : ℕ, ∀ st : Phase1State P H, P.T - st.R_fix.card ≤ fuel →
      ∃ st' : Phase1State P H,
        st'.R_fix.card = P.T ∨
        (st'.R_fix.card < P.T ∧
          ∀ a : Slot ℕ P.m, 0 < supp P H st'.R_fix st'.p_fix a →
            QuotaIndep P.m P.r (insert a (st'.R_fix.image st'.p_fix)) →
            P.A + 1 ≤ (supp P H st'.R_fix st'.p_fix a : ℚ)) := by
    intro fuel
    induction fuel with
    | zero =>
      intro st hfuel
      have hcard := st.hcard_le
      exact ⟨st, Or.inl (by omega)⟩
    | succ fuel ih =>
      intro st hfuel
      by_cases heq : st.R_fix.card = P.T
      · exact ⟨st, Or.inl heq⟩
      · have hlt : st.R_fix.card < P.T := lt_of_le_of_ne st.hcard_le heq
        by_cases hex :
            ∃ u₀ ∈ Finset.univ \ st.R_fix, ∃ c₀ ∈ rawRow P H st.R_fix st.p_fix u₀,
              QuotaIndep P.m P.r (insert c₀ (st.R_fix.image st.p_fix)) ∧
              (supp P H st.R_fix st.p_fix c₀ : ℚ) < P.A + 1
        · rcases hex with ⟨u₀, hu₀, c₀, hc₀_raw, hc₀_indep, hc₀_supp⟩
          let st' := phase1_step st hlt u₀ hu₀ c₀ hc₀_raw hc₀_indep hc₀_supp
          have hcard' : st'.R_fix.card = st.R_fix.card + 1 :=
            Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hu₀).2
          exact ih st' (by omega)
        · refine ⟨st, Or.inr ⟨hlt, ?_⟩⟩
          intro a hpos hind
          by_contra hltA
          push Not at hltA
          have hne : ((Finset.univ \ st.R_fix).filter
              (fun v => a ∈ rawRow P H st.R_fix st.p_fix v)).Nonempty :=
            Finset.card_pos.mp hpos
          obtain ⟨u₀, hu₀⟩ := hne
          rcases Finset.mem_filter.mp hu₀ with ⟨hu₀_rem, ha_raw⟩
          exact hex ⟨u₀, hu₀_rem, a, ha_raw, hind, hltA⟩
  exact hrec P.T (phase1_init P H hQR) (Nat.sub_le _ _)

/-! ## Unified Output Structure `PreparedBoard` -/

/-- Final prepared board after Case H or Case U, exposing everything Sections 4–5 need. -/
structure PreparedBoard (P : CoreParams) {G : SimpleGraph (Fin P.n)} (H : KCover G ℕ P.k) where
  R_fix : Finset (Fin P.n)
  p_fix : Fin P.n → Slot ℕ P.m
  hcard_lt : R_fix.card < P.n
  hinj : Set.InjOn p_fix (R_fix : Set (Fin P.n))
  hindep : QuotaIndep P.m P.r (R_fix.image p_fix)
  hmem : ∀ u ∈ R_fix, p_fix u ∈ initRow P H u
  hcf : ∀ u ∈ R_fix, ∀ v ∈ R_fix, ¬ slotBad P H u v (p_fix u) (p_fix v)
  hrado :
    ∃ f : Fin P.n → Slot ℕ P.m,
      Set.InjOn f ((Finset.univ \ R_fix : Finset (Fin P.n)) : Set (Fin P.n)) ∧
      (∀ v ∈ Finset.univ \ R_fix, f v ∈ rawRow P H R_fix p_fix v) ∧
      QuotaIndep P.m P.r (R_fix.image p_fix ∪ (Finset.univ \ R_fix).image f)
  hboard :
    ((∀ u ∈ Finset.univ \ R_fix,
        (Finset.univ \ R_fix).card + P.s ≤ (rawRow P H R_fix p_fix u).card + P.d) ∧
     (∀ a : Slot ℕ P.m, 0 < supp P H R_fix p_fix a →
        QuotaIndep P.m P.r (insert a (R_fix.image p_fix)) →
        P.A + 1 ≤ (supp P H R_fix p_fix a : ℚ)))
    ∨
    (∀ u ∈ Finset.univ \ R_fix,
        ((Finset.univ \ R_fix).card : ℚ) + (P.s : ℚ) + P.L ≤
          ((rawRow P H R_fix p_fix u).card : ℚ))

/-! ## Case H (`t < T`) Rado Verification -/

lemma preparedBoard_caseH (P : CoreParams) {G : SimpleGraph (Fin P.n)} [DecidableRel G.Adj]
    (hdeg : G.maxDegree ≤ P.Δ) (H : KCover G ℕ P.k) (hQR : QuotaRadoContract)
    (st : Phase1State P H) (hlt : st.R_fix.card < P.T)
    (hno_low : ∀ a : Slot ℕ P.m, 0 < supp P H st.R_fix st.p_fix a →
      QuotaIndep P.m P.r (insert a (st.R_fix.image st.p_fix)) →
      P.A + 1 ≤ (supp P H st.R_fix st.p_fix a : ℚ)) :
    Nonempty (PreparedBoard P H) := by
  classical
  let V_rem : Finset (Fin P.n) := Finset.univ \ st.R_fix
  let P_set : Finset (Slot ℕ P.m) := st.R_fix.image st.p_fix
  let B : Fin P.n → Finset (Slot ℕ P.m) := rawRow P H st.R_fix st.p_fix
  have hPcard : P_set.card = st.R_fix.card := Finset.card_image_of_injOn st.hinj
  have hVcard : V_rem.card = P.n - st.R_fix.card := by
    simp [V_rem, Finset.card_sdiff]
  have ht_lt_n : st.R_fix.card < P.n := lt_trans hlt P.hT_lt_n
  have hP_lt_n : P_set.card < (P.m - 1) * P.k + P.r := by
    rw [hPcard, P.hn_eq]; exact ht_lt_n
  have hV_pos : 0 < V_rem.card := by omega
  -- Extract Lemma 1 loop properties and rank lower bound from hQR
  obtain ⟨_, _, _, hrank_indep, hrank_lb, hloops_prop, hrado_crit⟩ := hQR
  obtain ⟨hloop_iff, _, hloop_closure⟩ :=
    hloops_prop P.m P.k P.r P.hm_pos P.hk P.hr_pos P.hr_le P_set st.hindep hP_lt_n
  -- Existence of a row with at least N - t slots (Eq. (4))
  have hex_good_row : ∃ vstar ∈ V_rem, P.N - st.R_fix.card ≤ (B vstar).card := by
    have hpart_sum :
        ∑ v ∈ V_rem, (B v).card +
          ∑ v ∈ V_rem, (colDel P H st.R_fix st.p_fix v).card +
          ∑ v ∈ V_rem, (conflictDel P H st.R_fix st.p_fix v).card =
          V_rem.card * P.N := by
      have := Finset.sum_congr rfl (fun v (_ : v ∈ V_rem) =>
        card_rawRow_add_colDel_add_conflictDel P H st.R_fix st.p_fix v)
      simpa [Finset.sum_add_distrib, B] using this
    have hconf_sum := sum_conflictDel_le P hdeg H st.R_fix V_rem st.p_fix
    have hsum_ge : V_rem.card * (P.N - st.R_fix.card) ≤ ∑ v ∈ V_rem, (B v).card := by
      have hpart_q :
          ((∑ v ∈ V_rem, (B v).card : ℕ) : ℚ) +
            ((∑ v ∈ V_rem, (colDel P H st.R_fix st.p_fix v).card : ℕ) : ℚ) +
            ((∑ v ∈ V_rem, (conflictDel P H st.R_fix st.p_fix v).card : ℕ) : ℚ) =
            (V_rem.card : ℚ) * (P.N : ℚ) := by
        exact_mod_cast hpart_sum
      have hconf_q :
          ((∑ v ∈ V_rem, (conflictDel P H st.R_fix st.p_fix v).card : ℕ) : ℚ) ≤
            (st.R_fix.card : ℚ) * (P.d : ℚ) := by
        exact_mod_cast hconf_sum
      have hAd_lt : P.A + (P.d : ℚ) < (V_rem.card : ℚ) := by
        rw [hVcard]; exact P.hCaseH_h_gt_Ad hlt
      have ht_nonneg : (0 : ℚ) ≤ (st.R_fix.card : ℚ) := Nat.cast_nonneg _
      have hloss_le :
          (st.R_fix.card : ℚ) * (P.A + (P.d : ℚ)) ≤
            (st.R_fix.card : ℚ) * (V_rem.card : ℚ) :=
        mul_le_mul_of_nonneg_left (le_of_lt hAd_lt) ht_nonneg
      have hN_ge_t : st.R_fix.card ≤ P.N := by have := P.hN_eq; omega
      have hsub_q : ((P.N - st.R_fix.card : ℕ) : ℚ) = (P.N : ℚ) - (st.R_fix.card : ℚ) := by
        have h1 : P.N - st.R_fix.card + st.R_fix.card = P.N := by omega
        have h1q : ((P.N - st.R_fix.card : ℕ) : ℚ) + (st.R_fix.card : ℚ) = (P.N : ℚ) := by
          exact_mod_cast h1
        linarith
      have hineq_q :
          ((V_rem.card * (P.N - st.R_fix.card) : ℕ) : ℚ) ≤
            ((∑ v ∈ V_rem, (B v).card : ℕ) : ℚ) := by
        rw [Nat.cast_mul, hsub_q]
        linarith [st.hcol_sum]
      exact_mod_cast hineq_q
    by_contra hnone
    push Not at hnone
    have hstrict : ∑ v ∈ V_rem, (B v).card < ∑ _v ∈ V_rem, (P.N - st.R_fix.card) :=
      Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hV_pos) hnone
    simp only [Finset.sum_const, smul_eq_mul] at hstrict
    omega
  -- Verify Rado's criterion
  have hrado_cond : ∀ S ⊆ V_rem,
      P_set.card + S.card ≤ quotaRank P.m P.r (P_set ∪ S.biUnion B) := by
    intro S hSV
    by_cases hSempty : S = ∅
    · subst hSempty
      simp [hrank_indep P.m P.r P_set st.hindep]
    · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSempty
      have hScard_le : S.card ≤ V_rem.card := Finset.card_le_card hSV
      by_cases hsmall : S.card + P.d ≤ V_rem.card
      · obtain ⟨v₀, hv₀⟩ := hSne
        have hdisj : Disjoint P_set (B v₀) := disjoint_image_rawRow P H st.R_fix st.p_fix v₀
        have hsub : P_set ∪ B v₀ ⊆ P_set ∪ S.biUnion B :=
          Finset.union_subset_union_right (Finset.subset_biUnion_of_mem B hv₀)
        have hcard_U :
            P_set.card + (B v₀).card ≤ (P_set ∪ S.biUnion B).card := by
          rw [← Finset.card_union_of_disjoint hdisj]
          exact Finset.card_le_card hsub
        have hrow : P.N ≤ (B v₀).card + st.R_fix.card + P.d :=
          card_rawRow_ge P hdeg H st.R_fix st.p_fix v₀
        have hlb := hrank_lb P.m P.k P.r P.hm_pos P.hk P.hr_pos P.hr_le (P_set ∪ S.biUnion B)
        rw [P.hn_eq] at hlb
        have hN_eq := P.hN_eq
        have hmin_ge : P_set.card + S.card ≤ min P.n ((P_set ∪ S.biUnion B).card - (P.k - P.r)) := by
          apply le_min
          · omega
          · unfold CoreParams.s at hN_eq
            omega
        exact hmin_ge.trans hlb
      · -- Large S: |V_rem \ S| < d, so S hits every positive-support nonloop
        obtain ⟨vstar, hvstar, hvstar_card⟩ := hex_good_row
        let Loops := allQuotaLoops P.m P.r P_set
        have hsub_vstar : B vstar ⊆ S.biUnion B ∪ Loops := by
          intro c hc
          by_cases hloop : c ∈ Loops
          · exact Finset.mem_union_right _ hloop
          · apply Finset.mem_union_left
            have hc_notP : c ∉ P_set := (mem_rawRow.mp hc).2.1
            have hc_indep : QuotaIndep P.m P.r (insert c P_set) := by
              by_contra hnot
              exact hloop ((hloop_iff c hc_notP).mp hnot)
            have hc_supp_pos : 0 < supp P H st.R_fix st.p_fix c := by
              unfold supp
              exact Finset.card_pos.mpr ⟨vstar, Finset.mem_filter.mpr ⟨hvstar, hc⟩⟩
            have hc_supp_ge : P.A + 1 ≤ (supp P H st.R_fix st.p_fix c : ℚ) :=
              hno_low c hc_supp_pos hc_indep
            have hc_supp_gt_d : P.d < supp P H st.R_fix st.p_fix c := by
              have hq : (P.d : ℚ) < (supp P H st.R_fix st.p_fix c : ℚ) :=
                lt_of_lt_of_le P.hCaseH_d_lt_A1 hc_supp_ge
              exact_mod_cast hq
            have hdiff_lt : (V_rem \ S).card < P.d := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSV]
              omega
            -- Some row in V_rem containing c must lie in S
            have hne_inter :
                ((V_rem.filter (fun v => c ∈ B v)) ∩ S).Nonempty := by
              by_contra hempty
              rw [Finset.not_nonempty_iff_eq_empty] at hempty
              have hsub_diff : V_rem.filter (fun v => c ∈ B v) ⊆ V_rem \ S := by
                intro v hv
                have hv_rem : v ∈ V_rem := (Finset.mem_filter.mp hv).1
                have hv_notS : v ∉ S := by
                  intro hvS
                  have : v ∈ (V_rem.filter (fun v => c ∈ B v)) ∩ S :=
                    Finset.mem_inter.mpr ⟨hv, hvS⟩
                  rw [hempty] at this
                  exact Finset.notMem_empty v this
                exact Finset.mem_sdiff.mpr ⟨hv_rem, hv_notS⟩
              have hle : supp P H st.R_fix st.p_fix c ≤ (V_rem \ S).card :=
                Finset.card_le_card hsub_diff
              omega
            obtain ⟨v, hv⟩ := hne_inter
            rcases Finset.mem_inter.mp hv with ⟨hvf, hvS⟩
            exact Finset.mem_biUnion.mpr ⟨v, hvS, (Finset.mem_filter.mp hvf).2⟩
        have hsub_union : P_set ∪ B vstar ⊆ (P_set ∪ S.biUnion B) ∪ Loops := by
          intro c hc
          rcases Finset.mem_union.mp hc with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
          · rcases Finset.mem_union.mp (hsub_vstar h2) with h2a | h2b
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2a)
            · exact Finset.mem_union_right _ h2b
        have hdisj_star : Disjoint P_set (B vstar) :=
          disjoint_image_rawRow P H st.R_fix st.p_fix vstar
        have hcard_big : P.N ≤ ((P_set ∪ S.biUnion B) ∪ Loops).card := by
          have h1 := Finset.card_le_card hsub_union
          rw [Finset.card_union_of_disjoint hdisj_star] at h1
          have hN_ge_t : st.R_fix.card ≤ P.N := by have := P.hN_eq; omega
          omega
        have hrank_big :=
          hrank_lb P.m P.k P.r P.hm_pos P.hk P.hr_pos P.hr_le ((P_set ∪ S.biUnion B) ∪ Loops)
        rw [P.hn_eq] at hrank_big
        have hN_eq := P.hN_eq
        have hrank_n : P.n ≤ quotaRank P.m P.r ((P_set ∪ S.biUnion B) ∪ Loops) := by
          have hmin : P.n ≤ min P.n (((P_set ∪ S.biUnion B) ∪ Loops).card - (P.k - P.r)) := by
            apply le_min (le_refl _)
            unfold CoreParams.s at hN_eq
            omega
          exact hmin.trans hrank_big
        rw [hloop_closure (P_set ∪ S.biUnion B) Finset.subset_union_left] at hrank_n
        omega
  have hrado_ex :=
    hrado_crit (Fin P.n) P.m P.r P.hm_pos V_rem P_set B st.hindep
      (fun v _ => disjoint_image_rawRow P H st.R_fix st.p_fix v) hrado_cond
  refine ⟨
    { R_fix := st.R_fix
      p_fix := st.p_fix
      hcard_lt := ht_lt_n
      hinj := st.hinj
      hindep := st.hindep
      hmem := st.hmem
      hcf := st.hcf
      hrado := hrado_ex
      hboard := Or.inl ⟨?_, hno_low⟩ }⟩
  intro u _
  have hrow := card_rawRow_ge P hdeg H st.R_fix st.p_fix u
  have hN_eq := P.hN_eq
  have hVcard' : (Finset.univ \ st.R_fix).card = P.n - st.R_fix.card := hVcard
  omega

/-! ## Case U (`t = T`) Exceptional-Row Fixing and Rado Verification -/

lemma preparedBoard_caseU (P : CoreParams) {G : SimpleGraph (Fin P.n)} [DecidableRel G.Adj]
    (hdeg : G.maxDegree ≤ P.Δ) (H : KCover G ℕ P.k) (hQR : QuotaRadoContract)
    (st : Phase1State P H) (heqT : st.R_fix.card = P.T) :
    Nonempty (PreparedBoard P H) := by
  classical
  let V_rem_T : Finset (Fin P.n) := Finset.univ \ st.R_fix
  let E_exc : Finset (Fin P.n) :=
    V_rem_T.filter (fun v => P.T < 2 * (colDel P H st.R_fix st.p_fix v).card)
  -- Step 1: Bound b = |E_exc| ≤ (n - d) / 2
  have hb_le : E_exc.card ≤ (P.n - P.d) / 2 := by
    by_cases hb0 : E_exc.card = 0
    · omega
    · have hb_pos : 0 < E_exc.card := Nat.pos_of_ne_zero hb0
      have hRne : st.R_fix.Nonempty := Finset.card_pos.mp (by have := P.hT_pos; omega)
      have hstrict_T :
          ((∑ v ∈ V_rem_T, (colDel P H st.R_fix st.p_fix v).card : ℕ) : ℚ) <
            (P.T : ℚ) * P.A := by
        simpa [V_rem_T, heqT] using st.hcol_sum_strict hRne
      have hsum_exc_le :
          ∑ v ∈ E_exc, (colDel P H st.R_fix st.p_fix v).card ≤
            ∑ v ∈ V_rem_T, (colDel P H st.R_fix st.p_fix v).card :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      have hsum_exc_gt :
          E_exc.card * P.T < 2 * ∑ v ∈ E_exc, (colDel P H st.R_fix st.p_fix v).card := by
        have hlt_each :
            ∀ v ∈ E_exc, P.T < 2 * (colDel P H st.R_fix st.p_fix v).card :=
          fun v hv => (Finset.mem_filter.mp hv).2
        have hsum_lt :
            ∑ _v ∈ E_exc, P.T < ∑ v ∈ E_exc, 2 * (colDel P H st.R_fix st.p_fix v).card :=
          Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hb_pos) hlt_each
        rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at hsum_lt
        exact hsum_lt
      have hT_pos_q : (0 : ℚ) < (P.T : ℚ) := Nat.cast_pos.mpr P.hT_pos
      have hb_lt_2A : (E_exc.card : ℚ) < 2 * P.A := by
        have h1 : (E_exc.card : ℚ) * (P.T : ℚ) <
            2 * ((∑ v ∈ E_exc, (colDel P H st.R_fix st.p_fix v).card : ℕ) : ℚ) := by
          exact_mod_cast hsum_exc_gt
        have h2 :
            ((∑ v ∈ E_exc, (colDel P H st.R_fix st.p_fix v).card : ℕ) : ℚ) ≤
              ((∑ v ∈ V_rem_T, (colDel P H st.R_fix st.p_fix v).card : ℕ) : ℚ) := by
          exact_mod_cast hsum_exc_le
        have h3 : (E_exc.card : ℚ) * (P.T : ℚ) < (2 * P.A) * (P.T : ℚ) := by linarith
        exact (mul_lt_mul_iff_left₀ hT_pos_q).mp h3
      exact P.hCaseU_b_le hb_lt_2A
  have hTb_le : P.T + E_exc.card ≤ P.n - P.d := by
    have := P.hT_add_floor
    omega
  have hdisj_RE : Disjoint st.R_fix E_exc := by
    rw [Finset.disjoint_right]
    intro v hv
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
  obtain ⟨_, _, _, hrank_indep, hrank_lb, hloops_prop, hrado_crit⟩ := hQR
  -- Step 2: Fix all vertices of E_exc one by one
  have hphase2 : ∀ S : Finset (Fin P.n), S ⊆ E_exc →
      ∃ p_cur : Fin P.n → Slot ℕ P.m,
        (∀ u ∈ st.R_fix, p_cur u = st.p_fix u) ∧
        Set.InjOn p_cur ((st.R_fix ∪ S : Finset (Fin P.n)) : Set (Fin P.n)) ∧
        QuotaIndep P.m P.r ((st.R_fix ∪ S).image p_cur) ∧
        (∀ u ∈ st.R_fix ∪ S, p_cur u ∈ initRow P H u) ∧
        (∀ u ∈ st.R_fix ∪ S, ∀ v ∈ st.R_fix ∪ S, ¬ slotBad P H u v (p_cur u) (p_cur v)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨st.p_fix, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
      · simpa using st.hinj
      · simpa using st.hindep
      · simpa using st.hmem
      · simpa using st.hcf
    | @insert v₀ S hv₀_notS ih =>
      intro hsub
      have hS_sub : S ⊆ E_exc := (Finset.subset_insert v₀ S).trans hsub
      have hv₀_E : v₀ ∈ E_exc := hsub (Finset.mem_insert_self v₀ S)
      have hv₀_notR : v₀ ∉ st.R_fix := Finset.disjoint_right.mp hdisj_RE hv₀_E
      obtain ⟨p_cur, hagree, hinj_c, hindep_c, hmem_c, hcf_c⟩ := ih hS_sub
      let R_cur := st.R_fix ∪ S
      let P_cur := R_cur.image p_cur
      have hv₀_notCur : v₀ ∉ R_cur := by
        simp [R_cur, hv₀_notR, hv₀_notS]
      have hdisj_RS : Disjoint st.R_fix S := Disjoint.mono_right hS_sub hdisj_RE
      have hR_card : R_cur.card = P.T + S.card := by
        rw [Finset.card_union_of_disjoint hdisj_RS, heqT]
      have hS_lt : S.card < E_exc.card := by
        have hle : (insert v₀ S).card ≤ E_exc.card := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hv₀_notS] at hle
        omega
      have hP_card : P_cur.card = R_cur.card := Finset.card_image_of_injOn hinj_c
      have hP_lt_n : P_cur.card < (P.m - 1) * P.k + P.r := by
        rw [hP_card, P.hn_eq]
        have := P.hd_pos
        have := P.hd_le
        omega
      obtain ⟨hloop_iff, hloop_card, _⟩ :=
        hloops_prop P.m P.k P.r P.hm_pos P.hk P.hr_pos P.hr_le P_cur hindep_c hP_lt_n
      have hrow_v₀ := card_rawRow_ge P hdeg H R_cur p_cur v₀
      have hN_eq := P.hN_eq
      have havail_pos :
          0 < ((rawRow P H R_cur p_cur v₀) \ allQuotaLoops P.m P.r P_cur).card := by
        have hle_diff :
            (rawRow P H R_cur p_cur v₀).card - (allQuotaLoops P.m P.r P_cur).card ≤
              ((rawRow P H R_cur p_cur v₀) \ allQuotaLoops P.m P.r P_cur).card :=
          Finset.le_card_sdiff _ _
        unfold CoreParams.s at hN_eq
        have := P.hd_le
        omega
      obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp havail_pos
      rcases Finset.mem_sdiff.mp hc₀ with ⟨hc₀_raw, hc₀_notloop⟩
      have hc₀_notP : c₀ ∉ P_cur := (mem_rawRow.mp hc₀_raw).2.1
      have hc₀_indep : QuotaIndep P.m P.r (insert c₀ P_cur) := by
        by_contra hnot
        exact hc₀_notloop ((hloop_iff c₀ hc₀_notP).mp hnot)
      let p' := Function.update p_cur v₀ c₀
      have hp'_eq : ∀ w ∈ R_cur, p' w = p_cur w := by
        intro w hw
        have hne : w ≠ v₀ := fun h => hv₀_notCur (h ▸ hw)
        simp [p', hne]
      have hR'_eq : st.R_fix ∪ insert v₀ S = insert v₀ R_cur := by
        ext x; simp [R_cur, or_comm]
      have himg' : (st.R_fix ∪ insert v₀ S).image p' = insert c₀ P_cur := by
        rw [hR'_eq]
        ext c
        simp only [Finset.mem_image, Finset.mem_insert, P_cur]
        constructor
        · rintro ⟨w, rfl | hw, rfl⟩
          · left; simp [p']
          · right; exact ⟨w, hw, (hp'_eq w hw).symm⟩
        · rintro (rfl | ⟨w, hw, rfl⟩)
          · exact ⟨v₀, Or.inl rfl, by simp [p']⟩
          · exact ⟨w, Or.inr hw, hp'_eq w hw⟩
      refine ⟨p', ?_, ?_, ?_, ?_, ?_⟩
      · intro u hu
        rw [hp'_eq u (Finset.mem_union_left S hu), hagree u hu]
      · rw [hR'_eq]
        intro x hx y hy hxy
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · rfl
        · exfalso
          rw [hp'_eq y hy] at hxy
          simp only [p', Function.update_self] at hxy
          exact hc₀_notP (Finset.mem_image.mpr ⟨y, hy, hxy.symm⟩)
        · exfalso
          rw [hp'_eq x hx] at hxy
          simp only [p', Function.update_self] at hxy
          exact hc₀_notP (Finset.mem_image.mpr ⟨x, hx, hxy⟩)
        · rw [hp'_eq x hx, hp'_eq y hy] at hxy
          exact hinj_c hx hy hxy
      · rw [himg']; exact hc₀_indep
      · rw [hR'_eq]
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · simpa [p'] using (mem_rawRow.mp hc₀_raw).1
        · rw [hp'_eq u hu]; exact hmem_c u hu
      · rw [hR'_eq]
        intro u hu v hv hbad
        rcases Finset.mem_insert.mp hu with rfl | hu' <;>
          rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact G.ne_of_adj (slotBad_adj hbad) rfl
        · rw [hp'_eq v hv'] at hbad
          simp only [p', Function.update_self] at hbad
          exact (mem_rawRow.mp hc₀_raw).2.2 v hv' (slotBad_symm hbad)
        · rw [hp'_eq u hu'] at hbad
          simp only [p', Function.update_self] at hbad
          exact (mem_rawRow.mp hc₀_raw).2.2 u hu' hbad
        · rw [hp'_eq u hu', hp'_eq v hv'] at hbad
          exact hcf_c u hu' v hv' hbad
  obtain ⟨p_fin, hagree, hinj_fin, hindep_fin, hmem_fin, hcf_fin⟩ := hphase2 E_exc (le_refl _)
  let R_fin : Finset (Fin P.n) := st.R_fix ∪ E_exc
  let V_fin : Finset (Fin P.n) := Finset.univ \ R_fin
  let P_fin : Finset (Slot ℕ P.m) := R_fin.image p_fin
  let B : Fin P.n → Finset (Slot ℕ P.m) := rawRow P H R_fin p_fin
  have hRfin_card : R_fin.card = P.T + E_exc.card := by
    rw [Finset.card_union_of_disjoint hdisj_RE, heqT]
  have hRfin_lt_n : R_fin.card < P.n := by
    have := P.hd_pos
    have := P.hd_le
    omega
  have hPfin_card : P_fin.card = R_fin.card := Finset.card_image_of_injOn hinj_fin
  have hVfin_card : V_fin.card = P.n - R_fin.card := by
    simp [V_fin, Finset.card_sdiff]
  -- Step 3: Surplus bound Eq. (5) on every final row v ∈ V_fin
  have hsurplus_nat : ∀ v ∈ V_fin,
      V_fin.card + P.s + (P.T - P.T / 2 - P.d) ≤ (B v).card := by
    intro v hv
    have hv_notRfin : v ∉ R_fin := (Finset.mem_sdiff.mp hv).2
    have hv_notR : v ∉ st.R_fix := fun h => hv_notRfin (Finset.mem_union_left _ h)
    have hv_notE : v ∉ E_exc := fun h => hv_notRfin (Finset.mem_union_right _ h)
    have hv_remT : v ∈ V_rem_T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_notR⟩
    have hcolT_le : (colDel P H st.R_fix st.p_fix v).card ≤ P.T / 2 := by
      have hnot : ¬ (P.T < 2 * (colDel P H st.R_fix st.p_fix v).card) := by
        intro hgt
        exact hv_notE (Finset.mem_filter.mpr ⟨hv_remT, hgt⟩)
      omega
    have hcol_sub :
        colDel P H R_fin p_fin v ⊆ colDel P H st.R_fix st.p_fix v ∪ E_exc.image p_fin := by
      intro c hc
      rcases mem_colDel.mp hc with ⟨hinit, hcPfin, hnobad_fin⟩
      rcases Finset.mem_image.mp hcPfin with ⟨u, hu, rfl⟩
      rcases Finset.mem_union.mp hu with huR | huE
      · apply Finset.mem_union_left
        rw [hagree u huR] at hinit hnobad_fin ⊢
        refine mem_colDel.mpr ⟨hinit, Finset.mem_image_of_mem st.p_fix huR, ?_⟩
        intro w hw
        rw [← hagree w hw]
        exact hnobad_fin w (Finset.mem_union_left _ hw)
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem p_fin huE)
    have hcol_fin_le : (colDel P H R_fin p_fin v).card ≤ P.T / 2 + E_exc.card := by
      calc
        (colDel P H R_fin p_fin v).card
          ≤ (colDel P H st.R_fix st.p_fix v ∪ E_exc.image p_fin).card :=
            Finset.card_le_card hcol_sub
        _ ≤ (colDel P H st.R_fix st.p_fix v).card + (E_exc.image p_fin).card :=
            Finset.card_union_le _ _
        _ ≤ P.T / 2 + E_exc.card := Nat.add_le_add hcolT_le Finset.card_image_le
    have hpart : (B v).card + (colDel P H R_fin p_fin v).card +
        (conflictDel P H R_fin p_fin v).card = P.N :=
      card_rawRow_add_colDel_add_conflictDel P H R_fin p_fin v
    have hconf := card_conflictDel_le P hdeg H R_fin p_fin v
    have hN_eq := P.hN_eq
    have hT_sub_d := P.hT_sub_half_ge_d
    have hhd := P.hd_le
    omega
  have hsurplus_rat : ∀ v ∈ V_fin,
      (V_fin.card : ℚ) + (P.s : ℚ) + P.L ≤ ((B v).card : ℚ) := by
    intro v hv
    have hnat := hsurplus_nat v hv
    have hq : (V_fin.card : ℚ) + (P.s : ℚ) + ((P.T - P.T / 2 - P.d : ℕ) : ℚ) ≤ ((B v).card : ℚ) := by
      exact_mod_cast hnat
    linarith [P.hT_sub_half_rat]
  -- Step 4: Verify Rado's criterion
  have hrado_cond : ∀ S ⊆ V_fin,
      P_fin.card + S.card ≤ quotaRank P.m P.r (P_fin ∪ S.biUnion B) := by
    intro S hSV
    by_cases hSempty : S = ∅
    · subst hSempty
      simp [hrank_indep P.m P.r P_fin hindep_fin]
    · obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hSempty
      have hv₀_fin : v₀ ∈ V_fin := hSV hv₀
      have hdisj : Disjoint P_fin (B v₀) := disjoint_image_rawRow P H R_fin p_fin v₀
      have hsub : P_fin ∪ B v₀ ⊆ P_fin ∪ S.biUnion B :=
        Finset.union_subset_union_right (Finset.subset_biUnion_of_mem B hv₀)
      have hcard_U : P_fin.card + (B v₀).card ≤ (P_fin ∪ S.biUnion B).card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card hsub
      have hsurp := hsurplus_nat v₀ hv₀_fin
      have hlb := hrank_lb P.m P.k P.r P.hm_pos P.hk P.hr_pos P.hr_le (P_fin ∪ S.biUnion B)
      rw [P.hn_eq] at hlb
      have hScard_le : S.card ≤ V_fin.card := Finset.card_le_card hSV
      have hmin : P_fin.card + S.card ≤ min P.n ((P_fin ∪ S.biUnion B).card - (P.k - P.r)) := by
        apply le_min
        · omega
        · change _ ≤ _ - P.s
          omega
      exact hmin.trans hlb
  have hrado_ex :=
    hrado_crit (Fin P.n) P.m P.r P.hm_pos V_fin P_fin B hindep_fin
      (fun v _ => disjoint_image_rawRow P H R_fin p_fin v) hrado_cond
  exact ⟨
    { R_fix := R_fin
      p_fix := p_fin
      hcard_lt := hRfin_lt_n
      hinj := hinj_fin
      hindep := hindep_fin
      hmem := hmem_fin
      hcf := hcf_fin
      hrado := hrado_ex
      hboard := Or.inr hsurplus_rat }⟩

/-- Main Section 3 entry point: produces a feasible `PreparedBoard` via Case H or Case U. -/
lemma prepareBoard (P : CoreParams) {G : SimpleGraph (Fin P.n)} [DecidableRel G.Adj]
    (hdeg : G.maxDegree ≤ P.Δ) (H : KCover G ℕ P.k) (hQR : QuotaRadoContract) :
    Nonempty (PreparedBoard P H) := by
  obtain ⟨st, hU | ⟨hlt, hH⟩⟩ := phase1_run P H hQR
  · exact preparedBoard_caseU P hdeg H hQR st hU
  · exact preparedBoard_caseH P hdeg H hQR st hlt hH

end LinearDP.GeneralDP
