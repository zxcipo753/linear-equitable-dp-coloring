module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Rat.Lemmas

@[expose] public section

/-!
# Spec-Gate for Linear Bounds on Equitable and Strongly Equitable DP-Coloring

This module states Theorems 1, 2, and 3 of
*Linear bounds for equitable and strongly equitable DP-coloring*
directly on Mathlib's `SimpleGraph`, with zero internal proof dependencies.

We also prove purely definitional / reindexing equivalences (`IsC4Free` vs.
unique common neighbors, universe lifting from `(Fin n, ℕ)` to arbitrary
`(V : Type u, C : Type v)`) so downstream modules can work concretely in
`Type 0` while certifying the full universe-polymorphic Spec-Gate.
-/

namespace LinearDP.SpecGate

universe u v

/-! ## Basic parameters and correspondence covers -/

/-- The equitable color-class ceiling `m = ⌈n / k⌉` (equals `0` when `n = 0`). -/
def cap (n k : ℕ) : ℕ :=
  (n + k - 1) / k

/-- The remainder `r = n - (m - 1) * k` (for `n > 0, k ≥ 1`, `1 ≤ r ≤ k` and
`(cap n k - 1) * k + rem n k = n`). -/
def rem (n k : ℕ) : ℕ :=
  n - (cap n k - 1) * k

lemma cap_zero (k : ℕ) : cap 0 k = 0 := by
  unfold cap
  cases k with
  | zero => simp
  | succ k =>
    simp [Nat.div_eq_of_lt]

lemma rem_zero (k : ℕ) : rem 0 k = 0 := by
  simp [rem]

lemma cap_pos {n k : ℕ} (hn : 0 < n) (hk : 0 < k) : 0 < cap n k := by
  unfold cap
  exact Nat.div_pos (by omega) hk

lemma cap_eq_one_of_le {n k : ℕ} (hn : 0 < n) (hnk : n ≤ k) : cap n k = 1 := by
  unfold cap
  have h1 : k ≤ n + k - 1 := by omega
  have h2 : n + k - 1 < 2 * k := by omega
  have hge : 1 ≤ (n + k - 1) / k := Nat.div_pos h1 (by omega)
  have hlt : (n + k - 1) / k < 2 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
  omega

lemma cap_mul_ge {n k : ℕ} (hk : 0 < k) : n ≤ cap n k * k := by
  unfold cap
  have hmod : (n + k - 1) / k * k + (n + k - 1) % k = n + k - 1 := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod (n + k - 1) k
  have hlt : (n + k - 1) % k < k := Nat.mod_lt _ hk
  omega

lemma pred_cap_mul_lt {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    (cap n k - 1) * k < n := by
  have hpos : 1 ≤ cap n k := cap_pos hn hk
  have hmul : cap n k * k ≤ n + k - 1 := by
    unfold cap
    rw [Nat.mul_comm]
    exact Nat.mul_div_le (n + k - 1) k
  have hsub : (cap n k - 1) * k + k = cap n k * k := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  omega

lemma rem_pos {n k : ℕ} (hn : 0 < n) (hk : 0 < k) : 0 < rem n k := by
  unfold rem
  have := pred_cap_mul_lt hn hk
  omega

lemma rem_le {n k : ℕ} (hn : 0 < n) (hk : 0 < k) : rem n k ≤ k := by
  unfold rem
  have hpos : 1 ≤ cap n k := cap_pos hn hk
  have hge := cap_mul_ge (n := n) hk
  have hsub : (cap n k - 1) * k + k = cap n k * k := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  omega

lemma mul_cap_add_rem {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    (cap n k - 1) * k + rem n k = n := by
  unfold rem
  have := pred_cap_mul_lt hn hk
  omega

lemma cap_ge_three_imp_two_thirds {n k : ℕ} (hk : 0 < k) (hm : 3 ≤ cap n k) :
    2 * k * cap n k ≤ 3 * n := by
  have hn : 0 < n := by
    by_contra h
    have : n = 0 := by omega
    subst this
    simp [cap_zero] at hm
  have hlt : (cap n k - 1) * k < n := pred_cap_mul_lt hn hk
  have h1 : (cap n k - 1) * k + 1 ≤ n := hlt
  have h2 : 3 * ((cap n k - 1) * k) + 3 ≤ 3 * n := by omega
  have h3 : 2 * k * cap n k ≤ 3 * ((cap n k - 1) * k) := by
    have : (cap n k - 1) * k + k = cap n k * k := by
      rw [← Nat.succ_mul]
      congr 1
      omega
    nlinarith
  omega

/-- A correspondence `k`-cover of a simple graph `G` with color ground set `C`:
every vertex `v` has a `k`-element list `list v`, and each edge `{u, v}` carries
a symmetric partial matching `bad u v` between `list u` and `list v`. -/
structure KCover {V : Type u} (G : SimpleGraph V) (C : Type v) (k : ℕ) where
  list : V → Finset C
  list_card : ∀ v, (list v).card = k
  bad : V → V → C → C → Prop
  bad_symm : ∀ {u v a b}, bad u v a b → bad v u b a
  bad_adj : ∀ {u v a b}, bad u v a b → G.Adj u v
  bad_mem_left : ∀ {u v a b}, bad u v a b → a ∈ list u
  bad_right_unique : ∀ {u v a b₁ b₂}, bad u v a b₁ → bad u v a b₂ → b₁ = b₂

namespace KCover

variable {V : Type u} {G : SimpleGraph V} {C : Type v} {k : ℕ}

lemma bad_mem_right (H : KCover G C k) {u v a b} (h : H.bad u v a b) : b ∈ H.list v :=
  H.bad_mem_left (H.bad_symm h)

lemma bad_left_unique (H : KCover G C k) {u v a₁ a₂ b}
    (h₁ : H.bad u v a₁ b) (h₂ : H.bad u v a₂ b) : a₁ = a₂ :=
  H.bad_right_unique (H.bad_symm h₁) (H.bad_symm h₂)

/-- A `k`-cover is *plain* if all vertex lists are identical. -/
def IsPlain (H : KCover G C k) : Prop :=
  ∀ u v : V, H.list u = H.list v

/-- An `H`-coloring picks one color from each vertex's list and avoids every
matched pair on every edge. -/
def IsColoring (H : KCover G C k) (f : V → C) : Prop :=
  (∀ v, f v ∈ H.list v) ∧ (∀ u v, G.Adj u v → ¬ H.bad u v (f u) (f v))

/-- The color class of `c` under a coloring `f`. -/
def colorClass [Fintype V] [DecidableEq C] (f : V → C) (c : C) : Finset V :=
  Finset.univ.filter (fun v => f v = c)

/-- The finite set of colors occurring `⌈|V|/k⌉` times under `f` (for `|V| > 0`,
`⌈|V|/k⌉ ≥ 1` so every such color lies in `Finset.univ.image f`). -/
def fullColors [Fintype V] [DecidableEq C] (k : ℕ) (f : V → C) : Finset C :=
  (Finset.univ.image f).filter (fun c => (colorClass f c).card = cap (Fintype.card V) k)

/-- An `H`-coloring is *equitable* if every color occurs at most `⌈|V|/k⌉` times. -/
def IsEquitableColoring [Fintype V] [DecidableEq C] (H : KCover G C k) (f : V → C) : Prop :=
  H.IsColoring f ∧ ∀ c : C, (colorClass f c).card ≤ cap (Fintype.card V) k

/-- An `H`-coloring is *strongly equitable* if it is equitable and at most
`r = |V| - (⌈|V|/k⌉ - 1) * k` colors occur `⌈|V|/k⌉` times. -/
def IsStronglyEquitableColoring [Fintype V] [DecidableEq C]
    (H : KCover G C k) (f : V → C) : Prop :=
  H.IsEquitableColoring f ∧ (fullColors k f).card ≤ rem (Fintype.card V) k

/-- An `H`-coloring is *injective* if distinct vertices receive distinct colors. -/
def IsInjectiveColoring (H : KCover G C k) (f : V → C) : Prop :=
  H.IsColoring f ∧ Function.Injective f

lemma mem_fullColors_iff [Fintype V] [DecidableEq C] {k : ℕ}
    (hn : 0 < Fintype.card V) (hk : 0 < k) (f : V → C) (c : C) :
    c ∈ fullColors k f ↔ (colorClass f c).card = cap (Fintype.card V) k := by
  simp only [fullColors, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · exact And.right
  · intro hcard
    refine ⟨?_, hcard⟩
    have hpos : 0 < (colorClass f c).card := by
      rw [hcard]
      exact cap_pos hn hk
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    exact ⟨v, (Finset.mem_filter.mp hv).2⟩

lemma isEquitableColoring_iff_injective_of_le [Fintype V] [DecidableEq C]
    (H : KCover G C k) (f : V → C)
    (hn : 1 ≤ Fintype.card V) (hnk : Fintype.card V ≤ k) :
    H.IsEquitableColoring f ↔ H.IsInjectiveColoring f := by
  have hcap : cap (Fintype.card V) k = 1 := cap_eq_one_of_le hn hnk
  constructor
  · rintro ⟨hcol, hle⟩
    refine ⟨hcol, ?_⟩
    intro u v huv
    have hcard : (colorClass f (f u)).card ≤ 1 := by
      simpa [hcap] using hle (f u)
    have hu : u ∈ colorClass f (f u) := by simp [colorClass]
    have hv : v ∈ colorClass f (f u) := by simp [colorClass, huv]
    exact Finset.card_le_one.mp hcard u hu v hv
  · rintro ⟨hcol, hinj⟩
    refine ⟨hcol, ?_⟩
    intro c
    rw [hcap]
    refine Finset.card_le_one.mpr ?_
    intro u hu v hv
    have hu' : f u = c := (Finset.mem_filter.mp hu).2
    have hv' : f v = c := (Finset.mem_filter.mp hv).2
    exact hinj (hu'.trans hv'.symm)

end KCover

/-! ## Transport along graph isomorphisms and color reindexings -/

/-- Pull back a `k`-cover along a graph isomorphism `iso : G ≃g G'` and a color
embedding `e : C ↪ C'` (applied in reverse via `C' → C` when `e` maps `H`'s colors). -/
def KCover.mapIsoAndColor {V : Type u} {W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    {C : Type v} {D : Type*} [DecidableEq D] {k : ℕ}
    (H : KCover G C k) (iso : G ≃g G') (φ : C → D)
    (hφ : Set.InjOn φ (⋃ v : V, (H.list v : Set C))) : KCover G' D k where
  list w := (H.list (iso.symm w)).image φ
  list_card w := by
    rw [Finset.card_image_of_injOn]
    · exact H.list_card (iso.symm w)
    · intro a ha b hb hab
      exact hφ (Set.mem_iUnion.mpr ⟨iso.symm w, ha⟩) (Set.mem_iUnion.mpr ⟨iso.symm w, hb⟩) hab
  bad w₁ w₂ d₁ d₂ :=
    ∃ a b, a ∈ H.list (iso.symm w₁) ∧ b ∈ H.list (iso.symm w₂) ∧
      φ a = d₁ ∧ φ b = d₂ ∧ H.bad (iso.symm w₁) (iso.symm w₂) a b
  bad_symm := by
    rintro w₁ w₂ d₁ d₂ ⟨a, b, ha, hb, rfl, rfl, hbad⟩
    exact ⟨b, a, hb, ha, rfl, rfl, H.bad_symm hbad⟩
  bad_adj := by
    rintro w₁ w₂ d₁ d₂ ⟨a, b, _, _, _, _, hbad⟩
    exact (iso.symm.map_rel_iff).mp (H.bad_adj hbad)
  bad_mem_left := by
    rintro w₁ w₂ d₁ d₂ ⟨a, b, ha, _, rfl, _, _⟩
    exact Finset.mem_image_of_mem φ ha
  bad_right_unique := by
    rintro w₁ w₂ d₁ d₂ d₂' ⟨a₁, b₁, ha₁, _, hφa₁, rfl, hbad₁⟩ ⟨a₂, b₂, ha₂, _, hφa₂, rfl, hbad₂⟩
    have ha : a₁ = a₂ :=
      hφ (Set.mem_iUnion.mpr ⟨iso.symm w₁, ha₁⟩)
         (Set.mem_iUnion.mpr ⟨iso.symm w₁, ha₂⟩) (hφa₁.trans hφa₂.symm)
    subst ha
    have hb : b₁ = b₂ := H.bad_right_unique hbad₁ hbad₂
    rw [hb]

lemma KCover.mapIsoAndColor_isPlain {V : Type u} {W : Type*}
    {G : SimpleGraph V} {G' : SimpleGraph W}
    {C : Type v} {D : Type*} [DecidableEq D] {k : ℕ}
    (H : KCover G C k) (iso : G ≃g G') (φ : C → D)
    (hφ : Set.InjOn φ (⋃ v : V, (H.list v : Set C))) (hp : H.IsPlain) :
    (H.mapIsoAndColor iso φ hφ).IsPlain := by
  intro w₁ w₂
  simp [KCover.mapIsoAndColor, hp (iso.symm w₁) (iso.symm w₂)]

/-- Pull back a coloring along `KCover.mapIsoAndColor`. -/
lemma KCover.pullback_coloring {V : Type u} {W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W}
    {C : Type v} {D : Type*} [DecidableEq C] [DecidableEq D] {k : ℕ}
    (H : KCover G C k) (iso : G ≃g G') (φ : C → D)
    (hφ : Set.InjOn φ (⋃ v : V, (H.list v : Set C)))
    {g : W → D} (hg : (H.mapIsoAndColor iso φ hφ).IsColoring g) :
    ∃ f : V → C, H.IsColoring f ∧ (∀ v : V, φ (f v) = g (iso v)) := by
  classical
  have hchoose : ∀ v : V, ∃ c ∈ H.list v, φ c = g (iso v) := by
    intro v
    have hmem : g (iso v) ∈ (H.mapIsoAndColor iso φ hφ).list (iso v) := hg.1 (iso v)
    simpa [KCover.mapIsoAndColor] using hmem
  choose f hf_mem hf_eq using hchoose
  refine ⟨f, ⟨hf_mem, ?_⟩, hf_eq⟩
  intro u v huv hbad
  have hadj' : G'.Adj (iso u) (iso v) := (iso.map_rel_iff).mpr huv
  apply hg.2 (iso u) (iso v) hadj'
  refine ⟨f u, f v, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hf_mem u
  · simpa using hf_mem v
  · exact hf_eq u
  · exact hf_eq v
  · simpa using hbad

lemma KCover.pullback_colorClass_card {V : Type u} {W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W}
    {C : Type v} {D : Type*} [DecidableEq C] [DecidableEq D]
    (iso : G ≃g G') (φ : C → D)
    {f : V → C} {g : W → D}
    (hfg : ∀ v, φ (f v) = g (iso v)) (c : C) :
    (KCover.colorClass f c).card ≤ (KCover.colorClass g (φ c)).card := by
  classical
  have hcard_eq : (KCover.colorClass f c).card =
      ((KCover.colorClass f c).image iso).card :=
    (Finset.card_image_of_injective _ iso.injective).symm
  rw [hcard_eq]
  apply Finset.card_le_card
  intro w hw
  rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
  have hfv : f v = c := (Finset.mem_filter.mp hv).2
  simp [KCover.colorClass, ← hfg v, hfv]

lemma KCover.pullback_colorClass_card_eq {V : Type u} {W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W}
    {C : Type v} {D : Type*} [DecidableEq C] [DecidableEq D] {k : ℕ}
    (H : KCover G C k) (iso : G ≃g G') (φ : C → D)
    (hφ : Set.InjOn φ (⋃ v : V, (H.list v : Set C)))
    {f : V → C} {g : W → D}
    (hf_mem : ∀ v, f v ∈ H.list v) (hfg : ∀ v, φ (f v) = g (iso v))
    {c : C} (hc : c ∈ ⋃ v : V, (H.list v : Set C)) :
    (KCover.colorClass f c).card = (KCover.colorClass g (φ c)).card := by
  classical
  refine Finset.card_bij (fun v _ => iso v) ?_ ?_ ?_
  · intro v hv
    have hfv : f v = c := (Finset.mem_filter.mp hv).2
    simp [KCover.colorClass, ← hfg v, hfv]
  · intro u _ v _ huv
    exact iso.injective huv
  · intro w hw
    refine ⟨iso.symm w, ?_, iso.apply_symm_apply w⟩
    have hgw : g w = φ c := (Finset.mem_filter.mp hw).2
    have hEq : φ (f (iso.symm w)) = φ c := by
      rw [hfg (iso.symm w), iso.apply_symm_apply, hgw]
    have hfmem' : f (iso.symm w) ∈ ⋃ v : V, (H.list v : Set C) :=
      Set.mem_iUnion.mpr ⟨iso.symm w, hf_mem (iso.symm w)⟩
    simp [KCover.colorClass, hφ hfmem' hc hEq]

lemma KCover.pullback_equitable {V : Type u} {W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W}
    {C : Type v} {D : Type*} [DecidableEq C] [DecidableEq D] {k : ℕ}
    (H : KCover G C k) (iso : G ≃g G') (φ : C → D)
    (hφ : Set.InjOn φ (⋃ v : V, (H.list v : Set C)))
    {g : W → D} (hg : (H.mapIsoAndColor iso φ hφ).IsEquitableColoring g) :
    ∃ f : V → C, H.IsEquitableColoring f := by
  obtain ⟨f, hfcol, hfg⟩ := H.pullback_coloring iso φ hφ hg.1
  refine ⟨f, hfcol, fun c => ?_⟩
  have hcardVW : Fintype.card V = Fintype.card W := Fintype.card_congr iso.toEquiv
  rw [hcardVW]
  exact (KCover.pullback_colorClass_card iso φ hfg c).trans (hg.2 (φ c))

lemma KCover.pullback_strongly_equitable {V : Type u} {W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W}
    {C : Type v} {D : Type*} [DecidableEq C] [DecidableEq D] {k : ℕ}
    (H : KCover G C k) (iso : G ≃g G') (φ : C → D)
    (hφ : Set.InjOn φ (⋃ v : V, (H.list v : Set C)))
    {g : W → D} (hg : (H.mapIsoAndColor iso φ hφ).IsStronglyEquitableColoring g) :
    ∃ f : V → C, H.IsStronglyEquitableColoring f := by
  classical
  obtain ⟨f, hfcol, hfg⟩ := H.pullback_coloring iso φ hφ hg.1.1
  have hcardVW : Fintype.card V = Fintype.card W := Fintype.card_congr iso.toEquiv
  refine ⟨f, ⟨hfcol, fun c => ?_⟩, ?_⟩
  · rw [hcardVW]
    exact (KCover.pullback_colorClass_card iso φ hfg c).trans (hg.1.2 (φ c))
  · rw [hcardVW]
    have himg : ((KCover.fullColors k f).image φ).card = (KCover.fullColors k f).card := by
      apply Finset.card_image_of_injOn
      intro a ha b hb hab
      have ha' : a ∈ Finset.univ.image f := (Finset.mem_filter.mp ha).1
      have hb' : b ∈ Finset.univ.image f := (Finset.mem_filter.mp hb).1
      rcases Finset.mem_image.mp ha' with ⟨va, _, rfl⟩
      rcases Finset.mem_image.mp hb' with ⟨vb, _, rfl⟩
      exact hφ (Set.mem_iUnion.mpr ⟨va, hfcol.1 va⟩) (Set.mem_iUnion.mpr ⟨vb, hfcol.1 vb⟩) hab
    rw [← himg]
    refine (Finset.card_le_card ?_).trans hg.2
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨c, hc, rfl⟩
    have hc_img : c ∈ Finset.univ.image f := (Finset.mem_filter.mp hc).1
    have hc_card : (KCover.colorClass f c).card = cap (Fintype.card V) k :=
      (Finset.mem_filter.mp hc).2
    rcases Finset.mem_image.mp hc_img with ⟨v, _, rfl⟩
    have hv_mem : f v ∈ ⋃ x : V, (H.list x : Set C) := Set.mem_iUnion.mpr ⟨v, hfcol.1 v⟩
    simp only [KCover.fullColors, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨⟨iso v, (hfg v).symm⟩, ?_⟩
    rw [← H.pullback_colorClass_card_eq iso φ hφ hfcol.1 hfg hv_mem, hc_card, hcardVW]

lemma KCover.pullback_injective {V : Type u} {W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W}
    {C : Type v} {D : Type*} [DecidableEq C] [DecidableEq D] {k : ℕ}
    (H : KCover G C k) (iso : G ≃g G') (φ : C → D)
    (hφ : Set.InjOn φ (⋃ v : V, (H.list v : Set C)))
    {g : W → D} (hg : (H.mapIsoAndColor iso φ hφ).IsInjectiveColoring g) :
    ∃ f : V → C, H.IsInjectiveColoring f := by
  obtain ⟨f, hfcol, hfg⟩ := H.pullback_coloring iso φ hφ hg.1
  refine ⟨f, hfcol, ?_⟩
  intro u v huv
  have h1 : g (iso u) = g (iso v) := by rw [← hfg u, ← hfg v, huv]
  exact iso.injective (hg.2 h1)

/-- Canonical injection of the finite color support `⋃ v, H.list v` into `ℕ`. -/
lemma exists_color_inj_nat {V : Type u} [Fintype V] {G : SimpleGraph V}
    {C : Type v} [DecidableEq C] {k : ℕ} (H : KCover G C k) :
    ∃ φ : C → ℕ, Set.InjOn φ (⋃ v : V, (H.list v : Set C)) := by
  classical
  let U : Finset C := Finset.univ.biUnion H.list
  let e := Fintype.equivFin U
  refine ⟨fun c => if hc : c ∈ U then (e ⟨c, hc⟩).val else 0, ?_⟩
  intro a ha b hb hab
  have haU : a ∈ U := by
    rcases Set.mem_iUnion.mp ha with ⟨v, hv⟩
    exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, hv⟩
  have hbU : b ∈ U := by
    rcases Set.mem_iUnion.mp hb with ⟨v, hv⟩
    exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, hv⟩
  simp only [haU, hbU, ↓reduceDIte] at hab
  have hfin : e ⟨a, haU⟩ = e ⟨b, hbU⟩ := Fin.ext hab
  have hsub : (⟨a, haU⟩ : U) = ⟨b, hbU⟩ := e.injective hfin
  exact congrArg Subtype.val hsub

/-! ## EDP / SEDP colorability and threshold functions `g(Δ)`, `g_se(Δ)` -/

/-- A finite graph `G` is EDP `k`-colorable if every `k`-cover over `ℕ`
(equivalently, over any color type `C`) admits an equitable coloring. -/
def EDPColorable {V : Type u} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ H : KCover G ℕ k, ∃ f : V → ℕ, H.IsEquitableColoring f

/-- A finite graph `G` is SEDP `k`-colorable if every `k`-cover over `ℕ`
(equivalently, over any color type `C`) admits a strongly equitable coloring. -/
def SEDPColorable {V : Type u} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ H : KCover G ℕ k, ∃ f : V → ℕ, H.IsStronglyEquitableColoring f

lemma edpColorable_iff_all_colors {V : Type u} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    EDPColorable G k ↔
      ∀ {C : Type v} [DecidableEq C] (H : KCover G C k),
        ∃ f : V → C, H.IsEquitableColoring f := by
  constructor
  · intro h C _ H
    obtain ⟨φ, hφ⟩ := exists_color_inj_nat H
    obtain ⟨g, hg⟩ := h (H.mapIsoAndColor SimpleGraph.Iso.refl φ hφ)
    exact H.pullback_equitable SimpleGraph.Iso.refl φ hφ hg
  · intro h H
    let φ : ℕ → ULift.{v} ℕ := ULift.up
    have hφ : Set.InjOn φ (⋃ v : V, (H.list v : Set ℕ)) := fun _ _ _ _ hab =>
      ULift.up.inj hab
    obtain ⟨g, hg⟩ := h (H.mapIsoAndColor SimpleGraph.Iso.refl φ hφ)
    exact H.pullback_equitable SimpleGraph.Iso.refl φ hφ hg

lemma sedpColorable_iff_all_colors {V : Type u} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    SEDPColorable G k ↔
      ∀ {C : Type v} [DecidableEq C] (H : KCover G C k),
        ∃ f : V → C, H.IsStronglyEquitableColoring f := by
  constructor
  · intro h C _ H
    obtain ⟨φ, hφ⟩ := exists_color_inj_nat H
    obtain ⟨g, hg⟩ := h (H.mapIsoAndColor SimpleGraph.Iso.refl φ hφ)
    exact H.pullback_strongly_equitable SimpleGraph.Iso.refl φ hφ hg
  · intro h H
    let φ : ℕ → ULift.{v} ℕ := ULift.up
    have hφ : Set.InjOn φ (⋃ v : V, (H.list v : Set ℕ)) := fun _ _ _ _ hab =>
      ULift.up.inj hab
    obtain ⟨g, hg⟩ := h (H.mapIsoAndColor SimpleGraph.Iso.refl φ hφ)
    exact H.pullback_strongly_equitable SimpleGraph.Iso.refl φ hφ hg

lemma SEDPColorable.toEDP {V : Type u} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : SEDPColorable G k) : EDPColorable G k :=
  fun H => let ⟨f, hf⟩ := h H; ⟨f, hf.1⟩

/-- Every finite graph of maximum degree at most `Δ` is EDP `k`-colorable for all `k ≥ k₀`. -/
def HasEDPFrom (Δ k₀ : ℕ) : Prop :=
  ∀ k, k₀ ≤ k →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.maxDegree ≤ Δ → EDPColorable G k

/-- Every finite graph of maximum degree at most `Δ` is SEDP `k`-colorable for all `k ≥ k₀`. -/
def HasSEDPFrom (Δ k₀ : ℕ) : Prop :=
  ∀ k, k₀ ≤ k →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.maxDegree ≤ Δ → SEDPColorable G k

lemma HasSEDPFrom.toHasEDPFrom {Δ k₀ : ℕ} (h : HasSEDPFrom Δ k₀) : HasEDPFrom Δ k₀ :=
  fun k hk n G _ hdeg => (h k hk n G hdeg).toEDP

/-- The equitable DP-coloring threshold `g(Δ)` from Kierstead–Kostochka–Xiang. -/
noncomputable def gThreshold (Δ : ℕ) : ℕ :=
  sInf {k₀ : ℕ | HasEDPFrom Δ k₀}

/-- The strongly equitable DP-coloring threshold `g_se(Δ)` from Kierstead–Kostochka–Xiang. -/
noncomputable def gSeThreshold (Δ : ℕ) : ℕ :=
  sInf {k₀ : ℕ | HasSEDPFrom Δ k₀}

lemma hasEDPFrom_iff_all_types (Δ k₀ : ℕ) :
    HasEDPFrom Δ k₀ ↔
      ∀ k, k₀ ≤ k →
        ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
          G.maxDegree ≤ Δ →
          ∀ {C : Type v} [DecidableEq C] (H : KCover G C k),
            ∃ f : V → C, H.IsEquitableColoring f := by
  constructor
  · intro h k hk V _ G _ hdeg C _ H
    classical
    let n := Fintype.card V
    let G' := G.overFin (rfl : Fintype.card V = n)
    let iso : G ≃g G' := G.overFinIso (rfl : Fintype.card V = n)
    have hdeg' : G'.maxDegree ≤ Δ := by rw [← iso.maxDegree_eq]; exact hdeg
    obtain ⟨φ, hφ⟩ := exists_color_inj_nat H
    obtain ⟨g, hg⟩ := h k hk n G' hdeg' (H.mapIsoAndColor iso φ hφ)
    exact H.pullback_equitable iso φ hφ hg
  · intro h k hk n G _ hdeg H
    let iso : G ≃g G.map (Equiv.ulift.{u}.symm.toEmbedding) :=
      SimpleGraph.Iso.map Equiv.ulift.{u}.symm G
    let G' := G.map (Equiv.ulift.{u}.symm.toEmbedding)
    classical
    have hdeg' : G'.maxDegree ≤ Δ := by rw [← iso.maxDegree_eq]; exact hdeg
    let φ : ℕ → ULift.{v} ℕ := ULift.up
    have hφ : Set.InjOn φ (⋃ v : Fin n, (H.list v : Set ℕ)) := fun _ _ _ _ hab =>
      ULift.up.inj hab
    obtain ⟨g, hg⟩ := h k hk G' hdeg' (H.mapIsoAndColor iso φ hφ)
    exact H.pullback_equitable iso φ hφ hg

lemma hasSEDPFrom_iff_all_types (Δ k₀ : ℕ) :
    HasSEDPFrom Δ k₀ ↔
      ∀ k, k₀ ≤ k →
        ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
          G.maxDegree ≤ Δ →
          ∀ {C : Type v} [DecidableEq C] (H : KCover G C k),
            ∃ f : V → C, H.IsStronglyEquitableColoring f := by
  constructor
  · intro h k hk V _ G _ hdeg C _ H
    classical
    let n := Fintype.card V
    let G' := G.overFin (rfl : Fintype.card V = n)
    let iso : G ≃g G' := G.overFinIso (rfl : Fintype.card V = n)
    have hdeg' : G'.maxDegree ≤ Δ := by rw [← iso.maxDegree_eq]; exact hdeg
    obtain ⟨φ, hφ⟩ := exists_color_inj_nat H
    obtain ⟨g, hg⟩ := h k hk n G' hdeg' (H.mapIsoAndColor iso φ hφ)
    exact H.pullback_strongly_equitable iso φ hφ hg
  · intro h k hk n G _ hdeg H
    let iso : G ≃g G.map (Equiv.ulift.{u}.symm.toEmbedding) :=
      SimpleGraph.Iso.map Equiv.ulift.{u}.symm G
    let G' := G.map (Equiv.ulift.{u}.symm.toEmbedding)
    classical
    have hdeg' : G'.maxDegree ≤ Δ := by rw [← iso.maxDegree_eq]; exact hdeg
    let φ : ℕ → ULift.{v} ℕ := ULift.up
    have hφ : Set.InjOn φ (⋃ v : Fin n, (H.list v : Set ℕ)) := fun _ _ _ _ hab =>
      ULift.up.inj hab
    obtain ⟨g, hg⟩ := h k hk G' hdeg' (H.mapIsoAndColor iso φ hφ)
    exact H.pullback_strongly_equitable iso φ hφ hg

/-! ## `C₄`-freeness and balanced exterior obstructions -/

/-- A simple graph is `C₄`-free if it contains no simple cycle of length `4`. -/
def IsC4Free {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ {a : V} (p : G.Walk a a), p.IsCycle → p.length ≠ 4

/-- `C₄`-freeness is equivalent to any two distinct vertices having at most one
common neighbor. -/
theorem isC4Free_iff_common_neighbor_unique {V : Type u} (G : SimpleGraph V) :
    IsC4Free G ↔
      ∀ u v : V, u ≠ v → ∀ x y : V,
        G.Adj u x → G.Adj v x → G.Adj u y → G.Adj v y → x = y := by
  constructor
  · intro hC4 u v huv x y hux hvx huy hvy
    by_contra hxy
    have hxu : x ≠ u := (G.ne_of_adj hux).symm
    have hxv : x ≠ v := (G.ne_of_adj hvx).symm
    have hyu : y ≠ u := (G.ne_of_adj huy).symm
    have hyv : y ≠ v := (G.ne_of_adj hvy).symm
    let p : G.Walk u u :=
      SimpleGraph.Walk.cons hux
        (SimpleGraph.Walk.cons hvx.symm
          (SimpleGraph.Walk.cons hvy
            (SimpleGraph.Walk.cons huy.symm SimpleGraph.Walk.nil)))
    have hp_cyc : p.IsCycle := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp [p]
        tauto
      · simp [p]
      · simp [p, List.nodup_cons]
        tauto
    exact hC4 p hp_cyc rfl
  · intro huniq a p hp hlen
    cases p with
    | nil => simp at hlen
    | cons h₁ p₁ =>
      cases p₁ with
      | nil => simp at hlen
      | cons h₂ p₂ =>
        cases p₂ with
        | nil => simp at hlen
        | cons h₃ p₃ =>
          cases p₃ with
          | nil => simp at hlen
          | cons h₄ p₄ =>
            cases p₄ with
            | nil =>
              have hnodup := hp.support_nodup
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil,
                or_false, not_or] at hnodup
              rcases hnodup with ⟨⟨_, hbd, _⟩, ⟨_, hca⟩, _, _⟩
              exact hbd (huniq _ _ (Ne.symm hca) _ _ h₁ h₂.symm h₄.symm h₃)
            | cons _ _ => simp at hlen

/-- A coloring on `Fin k` is *balanced* if any two color classes differ in size
by at most `1`. -/
def IsBalancedColoring {W : Type u} [Fintype W] {k : ℕ} (f : W → Fin k) : Prop :=
  ∀ c₁ c₂ : Fin k, (KCover.colorClass f c₁).card ≤ (KCover.colorClass f c₂).card + 1

/-- Every `k`-subset `X` of `V` admits a plain `k`-cover `H` of `G` and a balanced
exterior coloring of `G - X` respecting `H` that has no `H`-coloring extension
injective on `X`. -/
def HasExteriorObstruction {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ X : Finset V, X.card = k →
    ∃ (H : KCover G (Fin k) k) (f_ext : {v : V // v ∉ X} → Fin k),
      H.IsPlain ∧
      (∀ v : {v : V // v ∉ X}, f_ext v ∈ H.list v.1) ∧
      (∀ u v : {v : V // v ∉ X}, G.Adj u.1 v.1 → ¬ H.bad u.1 v.1 (f_ext u) (f_ext v)) ∧
      IsBalancedColoring f_ext ∧
      ¬ ∃ f : V → Fin k,
          H.IsColoring f ∧
          (∀ (v : V) (hv : v ∉ X), f v = f_ext ⟨v, hv⟩) ∧
          Set.InjOn f (X : Set V)

/-! ## Spec-Gate Statements for Theorems 1, 2, and 3 -/

/-- **Theorem 1** (General linear bounds for EDP and SEDP coloring):
1. `2Δ + 1 ≤ g(Δ) ≤ 100Δ` and `g(Δ) ≤ g_se(Δ) ≤ 332Δ` for all `Δ ≥ 1`, with the
   thresholds attaining universal EDP/SEDP colorability.
2. Direct universe-polymorphic `100Δ` EDP and `332Δ` SEDP bounds.
3. Strong equity at `k ≥ 200Δ` whenever `2 * k * ⌈n/k⌉ ≤ 3 * n` (in particular `⌈n/k⌉ ≥ 3`).
4. Injective `H`-coloring for `1 ≤ n ≤ k` whenever `k ≥ 100Δ`. -/
def Theorem1Stmt : Prop :=
  (∀ Δ : ℕ, 1 ≤ Δ →
    2 * Δ + 1 ≤ gThreshold Δ ∧
    gThreshold Δ ≤ 100 * Δ ∧
    HasEDPFrom Δ (gThreshold Δ) ∧
    gThreshold Δ ≤ gSeThreshold Δ ∧
    gSeThreshold Δ ≤ 332 * Δ ∧
    HasSEDPFrom Δ (gSeThreshold Δ)) ∧
  (∀ Δ k : ℕ, 1 ≤ Δ → 100 * Δ ≤ k →
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.maxDegree ≤ Δ →
      ∀ {C : Type v} [DecidableEq C] (H : KCover G C k),
        ∃ f : V → C, H.IsEquitableColoring f) ∧
  (∀ Δ k : ℕ, 1 ≤ Δ → 332 * Δ ≤ k →
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.maxDegree ≤ Δ →
      ∀ {C : Type v} [DecidableEq C] (H : KCover G C k),
        ∃ f : V → C, H.IsStronglyEquitableColoring f) ∧
  (∀ Δ k : ℕ, 1 ≤ Δ → 200 * Δ ≤ k →
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.maxDegree ≤ Δ →
      2 * k * cap (Fintype.card V) k ≤ 3 * Fintype.card V →
      ∀ {C : Type v} [DecidableEq C] (H : KCover G C k),
        ∃ f : V → C, H.IsStronglyEquitableColoring f) ∧
  (∀ Δ k : ℕ, 1 ≤ Δ → 200 * Δ ≤ k →
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.maxDegree ≤ Δ →
      3 ≤ cap (Fintype.card V) k →
      ∀ {C : Type v} [DecidableEq C] (H : KCover G C k),
        ∃ f : V → C, H.IsStronglyEquitableColoring f) ∧
  (∀ Δ k : ℕ, 1 ≤ Δ → 100 * Δ ≤ k →
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.maxDegree ≤ Δ →
      1 ≤ Fintype.card V → Fintype.card V ≤ k →
      ∀ {C : Type v} [DecidableEq C] (H : KCover G C k),
        ∃ f : V → C, H.IsInjectiveColoring f)

/-- **Theorem 2** (Plain covers and maximum degree one):
1. Every plain `k`-cover of a graph with `maxDegree ≤ Δ` (`Δ ≥ 1`) admits a
   strongly equitable coloring when `k ≥ ⌈1 + 256Δ/27⌉`.
2. In particular `k ≥ 10Δ` suffices for `Δ ≥ 2`.
3. For `Δ = 1`, every `k ≥ 3` suffices even for arbitrary `k`-covers. -/
def Theorem2Stmt : Prop :=
  (∀ Δ k : ℕ, 1 ≤ Δ → Nat.ceil ((1 : ℚ) + (256 : ℚ) * (Δ : ℚ) / 27) ≤ k →
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.maxDegree ≤ Δ →
      ∀ {C : Type v} [DecidableEq C] (H : KCover G C k),
        H.IsPlain →
        ∃ f : V → C, H.IsStronglyEquitableColoring f) ∧
  (∀ Δ k : ℕ, 2 ≤ Δ → 10 * Δ ≤ k →
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.maxDegree ≤ Δ →
      ∀ {C : Type v} [DecidableEq C] (H : KCover G C k),
        H.IsPlain →
        ∃ f : V → C, H.IsStronglyEquitableColoring f) ∧
  (∀ k : ℕ, 3 ≤ k →
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.maxDegree ≤ 1 →
      ∀ {C : Type v} [DecidableEq C] (H : KCover G C k),
        ∃ f : V → C, H.IsStronglyEquitableColoring f)

/-- **Theorem 3** (Quadratic exterior-extension barriers and constant-involution endpoint):
(a1) Any `C₄`-free `Δ`-regular graph with `|V| ≥ 2k` and `1 ≤ b ≤ k` satisfying
     `k < b(Δ - b + 1) - \binom{b}{2}` has an exterior-extension obstruction on every `k`-set.
(a2) For every prime `Δ ≥ 2`, there is a finite `C₄`-free `Δ`-regular graph realizing
     the `b = ⌊Δ/2⌋` obstruction range.
(a3) For every `Δ ≥ 2`, there is a single finite `Δ`-regular graph (of girth `> \binom{Δ}{2} + 1`)
     realizing the exterior-extension obstruction for all `1 ≤ k ≤ \binom{Δ}{2} + 1`.
(b)  Every graph on `n ≥ 1` vertices with `2Δ(G) < n` admits an injective coloring
     for every plain `n`-cover whose matchings all lie in a single involution. -/
def Theorem3Stmt : Prop :=
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (Δ k b : ℕ),
    IsC4Free G →
    G.IsRegularOfDegree Δ →
    2 * k ≤ Fintype.card V →
    1 ≤ b → b ≤ k →
    (k : ℤ) < (b : ℤ) * ((Δ : ℤ) - (b : ℤ) + 1) - ((b.choose 2 : ℕ) : ℤ) →
    HasExteriorObstruction G k) ∧
  (∀ Δ : ℕ, Nat.Prime Δ → 2 ≤ Δ →
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      IsC4Free G ∧
      G.IsRegularOfDegree Δ ∧
      ∀ k : ℕ, 1 ≤ k →
        (k : ℤ) < ((Δ / 2 : ℕ) : ℤ) * ((Δ : ℤ) - ((Δ / 2 : ℕ) : ℤ) + 1) -
          (((Δ / 2).choose 2 : ℕ) : ℤ) →
        2 * k ≤ n ∧ HasExteriorObstruction G k) ∧
  (∀ Δ : ℕ, 2 ≤ Δ →
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.IsRegularOfDegree Δ ∧
      ((Δ.choose 2 + 2 : ℕ) : ℕ∞) ≤ G.egirth ∧
      2 * (Δ.choose 2 + 1) ≤ n ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ Δ.choose 2 + 1 →
        HasExteriorObstruction G k) ∧
  (∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {C : Type v} [DecidableEq C] (H : KCover G C (Fintype.card V)),
    1 ≤ Fintype.card V →
    2 * G.maxDegree < Fintype.card V →
    H.IsPlain →
    (∃ τ : C → C, Function.Involutive τ ∧ ∀ u v a b, H.bad u v a b → b = τ a) →
    ∃ f : V → C, H.IsInjectiveColoring f)

/-! ## Universe-lifting helpers from `(Fin n, ℕ)` to `(Type u, Type v)` -/

lemma lift_twoHundredSEDP {Δ k : ℕ}
    (hfin : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.maxDegree ≤ Δ → 2 * k * cap n k ≤ 3 * n → SEDPColorable G k) :
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.maxDegree ≤ Δ →
      2 * k * cap (Fintype.card V) k ≤ 3 * Fintype.card V →
      ∀ {C : Type v} [DecidableEq C] (H : KCover G C k),
        ∃ f : V → C, H.IsStronglyEquitableColoring f := by
  intro V _ G _ hdeg hratio C _ H
  classical
  let n := Fintype.card V
  let G' := G.overFin (rfl : Fintype.card V = n)
  let iso : G ≃g G' := G.overFinIso (rfl : Fintype.card V = n)
  have hdeg' : G'.maxDegree ≤ Δ := by rw [← iso.maxDegree_eq]; exact hdeg
  obtain ⟨φ, hφ⟩ := exists_color_inj_nat H
  obtain ⟨g, hg⟩ := hfin n G' hdeg' hratio (H.mapIsoAndColor iso φ hφ)
  exact H.pullback_strongly_equitable iso φ hφ hg

lemma lift_plainSEDP {Δ k : ℕ}
    (hfin : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.maxDegree ≤ Δ → ∀ H : KCover G ℕ k, H.IsPlain →
        ∃ f : Fin n → ℕ, H.IsStronglyEquitableColoring f) :
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.maxDegree ≤ Δ →
      ∀ {C : Type v} [DecidableEq C] (H : KCover G C k),
        H.IsPlain →
        ∃ f : V → C, H.IsStronglyEquitableColoring f := by
  intro V _ G _ hdeg C _ H hplain
  classical
  let n := Fintype.card V
  let G' := G.overFin (rfl : Fintype.card V = n)
  let iso : G ≃g G' := G.overFinIso (rfl : Fintype.card V = n)
  have hdeg' : G'.maxDegree ≤ Δ := by rw [← iso.maxDegree_eq]; exact hdeg
  obtain ⟨φ, hφ⟩ := exists_color_inj_nat H
  have hplain' := H.mapIsoAndColor_isPlain iso φ hφ hplain
  obtain ⟨g, hg⟩ := hfin n G' hdeg' (H.mapIsoAndColor iso φ hφ) hplain'
  exact H.pullback_strongly_equitable iso φ hφ hg

lemma lift_hasExteriorObstruction {V : Type u} {W : Type*}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (iso : G ≃g G') {k : ℕ}
    (h : HasExteriorObstruction G' k) : HasExteriorObstruction G k := by
  intro X hX
  let X' : Finset W := X.image iso
  have hX' : X'.card = k := by
    rw [Finset.card_image_of_injective _ iso.injective, hX]
  obtain ⟨H', f_ext', hplain', hmem', hbad', hbal', hnoext'⟩ := h X' hX'
  have hφid : Set.InjOn (id : Fin k → Fin k) (⋃ w : W, (H'.list w : Set (Fin k))) :=
    fun _ _ _ _ h => h
  let H : KCover G (Fin k) k := H'.mapIsoAndColor iso.symm id hφid
  have hmem_iff : ∀ v : V, iso v ∉ X' ↔ v ∉ X := by
    intro v
    simp [X', Finset.mem_image, iso.injective.eq_iff]
  let f_ext : {v : V // v ∉ X} → Fin k :=
    fun v => f_ext' ⟨iso v.1, (hmem_iff v.1).mpr v.2⟩
  refine ⟨H, f_ext, H'.mapIsoAndColor_isPlain iso.symm id hφid hplain', ?_, ?_, ?_, ?_⟩
  · intro v
    simpa [H, KCover.mapIsoAndColor, f_ext] using hmem' ⟨iso v.1, (hmem_iff v.1).mpr v.2⟩
  · intro u v huv hbad
    rcases hbad with ⟨a, b, _, _, rfl, rfl, hbadH'⟩
    have hadj' : G'.Adj (iso u.1) (iso v.1) := (iso.map_rel_iff).mpr huv
    exact hbad' ⟨iso u.1, (hmem_iff u.1).mpr u.2⟩ ⟨iso v.1, (hmem_iff v.1).mpr v.2⟩ hadj'
      (by simpa [f_ext] using hbadH')
  · intro c₁ c₂
    have hcard_eq : ∀ c : Fin k,
        (KCover.colorClass f_ext c).card = (KCover.colorClass f_ext' c).card := by
      intro c
      refine Finset.card_bij
        (fun (v : {v : V // v ∉ X}) _ => (⟨iso v.1, (hmem_iff v.1).mpr v.2⟩ : {w : W // w ∉ X'}))
        ?_ ?_ ?_
      · intro v hv
        simp only [KCover.colorClass, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact hv
      · intro u _ v _ huv
        exact Subtype.ext (iso.injective (congrArg Subtype.val huv))
      · intro w hw
        have hnw : iso.symm w.1 ∉ X := by
          rw [← hmem_iff (iso.symm w.1), iso.apply_symm_apply]
          exact w.2
        refine ⟨⟨iso.symm w.1, hnw⟩, ?_, Subtype.ext (iso.apply_symm_apply w.1)⟩
        simp only [KCover.colorClass, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        have hsub : (⟨iso (iso.symm w.1), (hmem_iff (iso.symm w.1)).mpr hnw⟩ : {w : W // w ∉ X'}) = w :=
          Subtype.ext (iso.apply_symm_apply w.1)
        simpa [f_ext, hsub] using hw
    rw [hcard_eq c₁, hcard_eq c₂]
    exact hbal' c₁ c₂
  · rintro ⟨f, hfcol, hfext, hfinj⟩
    apply hnoext'
    refine ⟨fun w => f (iso.symm w), ⟨?_, ?_⟩, ?_, ?_⟩
    · intro w
      have := hfcol.1 (iso.symm w)
      simpa [H, KCover.mapIsoAndColor] using this
    · intro w₁ w₂ hadj' hbad'
      have hadj : G.Adj (iso.symm w₁) (iso.symm w₂) := (iso.symm.map_rel_iff).mpr hadj'
      apply hfcol.2 (iso.symm w₁) (iso.symm w₂) hadj
      refine ⟨f (iso.symm w₁), f (iso.symm w₂), ?_, ?_, rfl, rfl, ?_⟩
      · have := hfcol.1 (iso.symm w₁)
        simpa [H, KCover.mapIsoAndColor] using this
      · have := hfcol.1 (iso.symm w₂)
        simpa [H, KCover.mapIsoAndColor] using this
      · simpa using hbad'
    · intro w hw
      have hnw : iso.symm w ∉ X := by
        rw [← hmem_iff (iso.symm w), iso.apply_symm_apply]
        exact hw
      have := hfext (iso.symm w) hnw
      have hsub : (⟨iso (iso.symm w), (hmem_iff (iso.symm w)).mpr hnw⟩ : {w : W // w ∉ X'}) = ⟨w, hw⟩ :=
        Subtype.ext (iso.apply_symm_apply w)
      simpa [f_ext, hsub] using this
    · intro w₁ hw₁ w₂ hw₂ heq
      rcases Finset.mem_image.mp hw₁ with ⟨u₁, hu₁, rfl⟩
      rcases Finset.mem_image.mp hw₂ with ⟨u₂, hu₂, rfl⟩
      simp only [iso.symm_apply_apply] at heq
      rw [hfinj hu₁ hu₂ heq]

lemma lift_constInvolution
    (hfin : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (H : KCover G (Fin n) n),
      1 ≤ n → 2 * G.maxDegree < n → H.IsPlain →
      (∃ τ : Fin n → Fin n, Function.Involutive τ ∧ ∀ u v a b, H.bad u v a b → b = τ a) →
      ∃ f : Fin n → Fin n, H.IsInjectiveColoring f) :
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {C : Type v} [DecidableEq C] (H : KCover G C (Fintype.card V)),
      1 ≤ Fintype.card V →
      2 * G.maxDegree < Fintype.card V →
      H.IsPlain →
      (∃ τ : C → C, Function.Involutive τ ∧ ∀ u v a b, H.bad u v a b → b = τ a) →
      ∃ f : V → C, H.IsInjectiveColoring f := by
  intro V _ G _ C _ H hn hdeg hplain ⟨τ, hτ_inv, hτ_bad⟩
  classical
  let n := Fintype.card V
  have hVne : Nonempty V := Fintype.card_pos_iff.mp hn
  let v₀ : V := Classical.arbitrary V
  let P₀ : Finset C := H.list v₀
  have hP₀_card : P₀.card = n := H.list_card v₀
  let e : P₀ ≃ Fin n := (Fintype.equivFin P₀).trans (finCongr (by simpa using hP₀_card))
  let φ : C → Fin n := fun c => if hc : c ∈ P₀ then e ⟨c, hc⟩ else ⟨0, hn⟩
  have hsupp : ∀ v : V, H.list v = P₀ := fun v => hplain v v₀
  have hφ : Set.InjOn φ (⋃ v : V, (H.list v : Set C)) := by
    intro a ha b hb hab
    have haP : a ∈ P₀ := by
      rcases Set.mem_iUnion.mp ha with ⟨v, hv⟩
      simpa [hsupp v] using hv
    have hbP : b ∈ P₀ := by
      rcases Set.mem_iUnion.mp hb with ⟨v, hv⟩
      simpa [hsupp v] using hv
    simp only [φ, haP, hbP, ↓reduceDIte] at hab
    exact congrArg Subtype.val (e.injective hab)
  let G' := G.overFin (rfl : Fintype.card V = n)
  let iso : G ≃g G' := G.overFinIso (rfl : Fintype.card V = n)
  have hdeg' : 2 * G'.maxDegree < n := by rw [← iso.maxDegree_eq]; exact hdeg
  let H' : KCover G' (Fin n) n := H.mapIsoAndColor iso φ hφ
  have hplain' : H'.IsPlain := H.mapIsoAndColor_isPlain iso φ hφ hplain
  let τ' : Fin n → Fin n := fun i =>
    let c := (e.symm i).1
    if hτc : τ c ∈ P₀ then e ⟨τ c, hτc⟩ else i
  have hτ'_inv : Function.Involutive τ' := by
    intro i
    dsimp only [τ']
    split_ifs with h1 h2
    · have hEq : (e.symm (e ⟨τ (e.symm i).1, h1⟩)).1 = τ (e.symm i).1 := by simp
      have hττ : τ (e.symm (e ⟨τ (e.symm i).1, h1⟩)).1 = (e.symm i).1 := by
        rw [hEq, hτ_inv]
      have hsub : (⟨τ (e.symm (e ⟨τ (e.symm i).1, h1⟩)).1, h2⟩ : P₀) = e.symm i :=
        Subtype.ext hττ
      rw [hsub, Equiv.apply_symm_apply]
    · exfalso
      apply h2
      have hEq : (e.symm (e ⟨τ (e.symm i).1, h1⟩)).1 = τ (e.symm i).1 := by simp
      rw [hEq, hτ_inv]
      exact (e.symm i).2
    · rfl
  have hτ'_bad : ∀ w₁ w₂ i j, H'.bad w₁ w₂ i j → j = τ' i := by
    rintro w₁ w₂ i j ⟨a, b, ha, hb, rfl, rfl, hbad⟩
    have haP : a ∈ P₀ := by simpa [hsupp (iso.symm w₁)] using ha
    have hbP : b ∈ P₀ := by simpa [hsupp (iso.symm w₂)] using hb
    have hba : b = τ a := hτ_bad _ _ _ _ hbad
    have hφa : φ a = e ⟨a, haP⟩ := by simp [φ, haP]
    have hφb : φ b = e ⟨b, hbP⟩ := by simp [φ, hbP]
    rw [hφa, hφb]
    dsimp only [τ']
    have heq1 : (e.symm (e ⟨a, haP⟩)).1 = a := by simp
    have hτaP : τ (e.symm (e ⟨a, haP⟩)).1 ∈ P₀ := by rw [heq1, ← hba]; exact hbP
    simp only [hτaP, ↓reduceDIte]
    congr 1
    exact Subtype.ext (by simp [hba])
  obtain ⟨g, hg⟩ := hfin n G' H' hn hdeg' hplain' ⟨τ', hτ'_inv, hτ'_bad⟩
  exact H.pullback_injective iso φ hφ hg

end LinearDP.SpecGate
