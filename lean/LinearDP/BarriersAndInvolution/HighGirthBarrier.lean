module

public import LinearDP.BarriersAndInvolution.ExteriorObstruction
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# High-Girth Regular Graph Exterior-Extension Barrier (Theorem 3(a3))

1. **Forest degree-sum lemma**: In any `Δ`-regular graph (`Δ ≥ 2`) with
   `egirth ≥ \binom{Δ}{2} + 2`, every `k`-subset `X` with `1 ≤ k ≤ \binom{Δ}{2} + 1`
   induces an acyclic subgraph, forcing some vertex count to violate `e_j < j` and
   hence yielding `HasExteriorObstruction G k`.
2. **Explicit high-girth Cayley graph**: Using involution generators `σ_i` acting on
   reduced words of length `≤ g = \binom{Δ}{2} + 1` over `Fin Δ`, the Cayley graph on
   `Fin (2 * g) × Equiv.Perm (ReducedWord Δ g)` is finite, `Δ`-regular, of order
   `≥ 2 * g`, and of girth `≥ g + 1`.
-/

namespace LinearDP.BarriersAndInvolution

open LinearDP.SpecGate

/-! ## Part 1: Forest Degree-Sum Obstruction -/

/-- Every finite nonempty acyclic graph has at most `|V| - 1` edges. -/
private lemma isAcyclic_card_edgeFinset_add_one_le {W : Type*} [Fintype W] [Nonempty W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hH : H.IsAcyclic) :
    H.edgeFinset.card + 1 ≤ Fintype.card W := by
  classical
  have htop : (⊤ : SimpleGraph W).Connected := by
    refine ⟨fun u v => ?_⟩
    by_cases h : u = v
    · subst h
      exact SimpleGraph.Reachable.refl u
    · exact SimpleGraph.Adj.reachable h
  obtain ⟨T, hHT, _, hT⟩ := htop.exists_isTree_le_of_le_of_isAcyclic le_top hH
  have hsub : H.edgeFinset ⊆ T.edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hHT he
  have hcardT : T.edgeFinset.card + 1 = Fintype.card W := hT.card_edgeFinset
  have hle : H.edgeFinset.card ≤ T.edgeFinset.card := Finset.card_le_card hsub
  omega

/-- Edges of `G` with both endpoints in `S`. -/
private def internalEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S)

/-- Edges of `G` with one endpoint in `A` and the other in `B`. -/
private def crossEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => (∃ u ∈ A, u ∈ e) ∧ (∃ v ∈ B, v ∈ e))

private lemma card_internalEdges_eq_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (internalEdges G S).card = (G.induce (S : Set V)).edgeFinset.card := by
  classical
  symm
  refine Finset.card_bij (fun (e : Sym2 {v : V // v ∈ S}) _ => e.map Subtype.val) ?_ ?_ ?_
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      simp only [internalEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      refine ⟨he, ?_⟩
      intro v hv
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact a.2
      · exact b.2
  · intro e₁ _ e₂ _ heq
    exact Sym2.map.injective Subtype.val_injective heq
  · intro e he
    simp only [internalEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      have ha : a ∈ S := he.2 a (Sym2.mem_mk_left a b)
      have hb : b ∈ S := he.2 b (Sym2.mem_mk_right a b)
      refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, by simp⟩
      rw [SimpleGraph.mem_edgeFinset]
      exact he.1

private lemma sum_internal_deg_eq_twice_internalEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) :
    D.sum (fun x => (G.neighborFinset x ∩ D).card) = 2 * (internalEdges G D).card := by
  classical
  rw [card_internalEdges_eq_induce]
  let H : SimpleGraph {v : V // v ∈ D} := G.induce (D : Set V)
  have hshake : ∑ x : {v : V // v ∈ D}, H.degree x = 2 * H.edgeFinset.card :=
    H.sum_degrees_eq_twice_card_edges
  rw [← hshake]
  have hdeg : ∀ x : {v : V // v ∈ D}, H.degree x = (G.neighborFinset x.1 ∩ D).card := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun (y : {v : V // v ∈ D}) _ => y.1) ?_ ?_ ?_
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x.1 y.1).mpr hy, y.2⟩
    · intro y₁ _ y₂ _ heq
      exact Subtype.ext heq
    · intro y hy
      rcases Finset.mem_inter.mp hy with ⟨hyadj, hyD⟩
      refine ⟨⟨y, hyD⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact (G.mem_neighborFinset x.1 y).mp hyadj
  calc D.sum (fun x => (G.neighborFinset x ∩ D).card)
      = ∑ x : {v : V // v ∈ D}, (G.neighborFinset x.1 ∩ D).card :=
        (Finset.sum_coe_sort D (fun x => (G.neighborFinset x ∩ D).card)).symm
    _ = ∑ x : {v : V // v ∈ D}, H.degree x := by
        refine Finset.sum_congr rfl (fun x _ => (hdeg x).symm)

private lemma sum_cross_deg_eq_card_crossEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D X : Finset V) :
    D.sum (fun x => (G.neighborFinset x ∩ (X \ D)).card) = (crossEdges G D (X \ D)).card := by
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun (p : Σ _ : V, V) _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
    rcases Finset.mem_inter.mp hp2 with ⟨hadj, hxd⟩
    simp only [crossEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    refine ⟨(G.mem_neighborFinset p.1 p.2).mp hadj,
      ⟨p.1, hp1, Sym2.mem_mk_left _ _⟩, ⟨p.2, hxd, Sym2.mem_mk_right _ _⟩⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_sigma.mp hp₁ with ⟨h1D, h12⟩
    rcases Finset.mem_sigma.mp hp₂ with ⟨h2D, h22⟩
    have h1notD : p₁.2 ∉ D := (Finset.mem_sdiff.mp (Finset.mem_inter.mp h12).2).2
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · cases p₁; cases p₂; simp only at h1 h2; subst h1; subst h2; rfl
    · exfalso
      exact h1notD (h2 ▸ h2D)
  · intro e he
    simp only [crossEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    rcases he with ⟨hadj, ⟨u, huD, hue⟩, ⟨v, hvXD, hve⟩⟩
    have hvnotD : v ∉ D := (Finset.mem_sdiff.mp hvXD).2
    have huv : u ≠ v := fun h => hvnotD (h ▸ huD)
    have he_eq : s(u, v) = e := by
      induction e using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp hue with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hve with rfl | rfl
        · exact False.elim (huv rfl)
        · rfl
        · exact Sym2.eq_swap
        · exact False.elim (huv rfl)
    refine ⟨⟨u, v⟩, ?_, he_eq⟩
    refine Finset.mem_sigma.mpr ⟨huD, Finset.mem_inter.mpr ⟨?_, hvXD⟩⟩
    rw [SimpleGraph.mem_neighborFinset]
    rw [← he_eq] at hadj
    exact hadj

private lemma card_internal_plus_cross_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D X : Finset V} (hDX : D ⊆ X) :
    (internalEdges G D).card + (crossEdges G D (X \ D)).card ≤ (internalEdges G X).card := by
  have hdisj : Disjoint (internalEdges G D) (crossEdges G D (X \ D)) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    have h1 := (Finset.mem_filter.mp he1).2
    rcases (Finset.mem_filter.mp he2).2 with ⟨_, ⟨v, hvXD, hve⟩⟩
    exact (Finset.mem_sdiff.mp hvXD).2 (h1 v hve)
  have hsub : internalEdges G D ∪ crossEdges G D (X \ D) ⊆ internalEdges G X := by
    intro e he
    rcases Finset.mem_union.mp he with he1 | he2
    · rcases Finset.mem_filter.mp he1 with ⟨hedge, hall⟩
      exact Finset.mem_filter.mpr ⟨hedge, fun v hv => hDX (hall v hv)⟩
    · rcases Finset.mem_filter.mp he2 with ⟨hedge, ⟨u, huD, hue⟩, ⟨v, hvXD, hve⟩⟩
      have hvnotD : v ∉ D := (Finset.mem_sdiff.mp hvXD).2
      have hvX : v ∈ X := (Finset.mem_sdiff.mp hvXD).1
      have huX : u ∈ X := hDX huD
      have huv : u ≠ v := fun h => hvnotD (h ▸ huD)
      refine Finset.mem_filter.mpr ⟨hedge, ?_⟩
      induction e using Sym2.ind with
      | _ a b =>
        intro w hw
        rcases Sym2.mem_iff.mp hue with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hve with rfl | rfl
        · exact False.elim (huv rfl)
        · rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
        · rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
        · exact False.elim (huv rfl)
  rw [← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_card hsub

private lemma induce_isAcyclic_of_egirth {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {g : ℕ} (hgirth : ((g + 1 : ℕ) : ℕ∞) ≤ G.egirth)
    (S : Finset V) (hScard : S.card ≤ g) :
    (G.induce (S : Set V)).IsAcyclic := by
  intro a p hp
  let q : G.Walk a.1 a.1 := p.map (SimpleGraph.Embedding.induce (S : Set V)).toHom
  have hq_cyc : q.IsCycle := hp.map Subtype.val_injective
  have hq_len : q.length = p.length := SimpleGraph.Walk.length_map _ _
  have hge_enat : ((g + 1 : ℕ) : ℕ∞) ≤ (q.length : ℕ∞) :=
    le_trans hgirth hq_cyc.egirth_le_length
  have hge : g + 1 ≤ p.length := by
    rw [← hq_len]
    exact_mod_cast hge_enat
  have htail_len : p.support.tail.length = p.length := by
    simp [SimpleGraph.Walk.length_support]
  have hle_card : p.support.tail.length ≤ Fintype.card {v : V // v ∈ S} :=
    hp.support_nodup.length_le_card
  have hcard_eq : Fintype.card {v : V // v ∈ S} = S.card := Fintype.card_coe S
  omega

private lemma two_mul_choose_two_add (Δ : ℕ) (hΔ : 1 ≤ Δ) :
    2 * Δ.choose 2 + Δ = Δ * Δ := by
  induction Δ with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.mul_add]
      have hih := ih (by omega)
      have hmul : (m + 1 + 1) * (m + 1 + 1) = (m + 1) * (m + 1) + 2 * (m + 1) + 1 := by ring
      have hch : (m + 1).choose (Nat.succ 1) = (m + 1).choose 2 := rfl
      rw [hch]
      omega

/-- **Forest Degree-Sum Barrier**: Every `Δ`-regular graph (`Δ ≥ 2`) with
`egirth ≥ \binom{Δ}{2} + 2` has `HasExteriorObstruction G k` for all
`1 ≤ k ≤ \binom{Δ}{2} + 1`. -/
theorem high_girth_exterior_obstruction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ k : ℕ}
    (hΔ : 2 ≤ Δ) (hk1 : 1 ≤ k) (hkg : k ≤ Δ.choose 2 + 1)
    (hreg : G.IsRegularOfDegree Δ)
    (hgirth : ((Δ.choose 2 + 2 : ℕ) : ℕ∞) ≤ G.egirth) :
    HasExteriorObstruction G k := by
  refine hasExteriorObstruction_of_forall_low_extDeg G hk1 ?_
  intro X hX hall
  -- Step 1: `e_1 = 0` forces `Δ + 1 ≤ k`.
  have hL1 : 1 ≤ (X.filter (fun x => extDeg G X x < 1)).card := hall 1 le_rfl hk1
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < (X.filter (fun x => extDeg G X x < 1)).card)
  rcases Finset.mem_filter.mp hx₀ with ⟨hx₀X, hx₀ext⟩
  have hNsub : G.neighborFinset x₀ ⊆ X := by
    have hx₀0 : (extNeighbors G X x₀).card = 0 := by
      dsimp [extDeg] at hx₀ext
      omega
    have hempty : extNeighbors G X x₀ = ∅ := Finset.card_eq_zero.mp hx₀0
    intro y hy
    by_contra hyX
    have : y ∈ extNeighbors G X x₀ := Finset.mem_sdiff.mpr ⟨hy, hyX⟩
    rw [hempty] at this
    exact Finset.notMem_empty y this
  have hΔ_lt_k : Δ < k := by
    have hsub : insert x₀ (G.neighborFinset x₀) ⊆ X := Finset.insert_subset hx₀X hNsub
    have hnotmem : x₀ ∉ G.neighborFinset x₀ := by
      simp [SimpleGraph.mem_neighborFinset]
    have hcard_ins : (insert x₀ (G.neighborFinset x₀)).card = Δ + 1 := by
      rw [Finset.card_insert_of_notMem hnotmem, SimpleGraph.card_neighborFinset_eq_degree, hreg x₀]
    have hle := Finset.card_le_card hsub
    omega
  -- Step 2: Greedily select `D ⊆ X` of size `Δ` with `∑_{x ∈ D} extDeg G X x ≤ \binom{Δ}{2}`.
  have hgreedy : ∀ t : ℕ, t ≤ Δ →
      ∃ D : Finset V, D ⊆ X ∧ D.card = t ∧ D.sum (extDeg G X) ≤ t.choose 2 := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨∅, Finset.empty_subset X, rfl, by simp⟩
    | succ t ih =>
      intro ht
      obtain ⟨D, hDX, hDcard, hDsum⟩ := ih (by omega)
      have hLt : t + 1 ≤ (X.filter (fun x => extDeg G X x < t + 1)).card :=
        hall (t + 1) (by omega) (by omega)
      have hne : ((X.filter (fun x => extDeg G X x < t + 1)) \ D).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : X.filter (fun x => extDeg G X x < t + 1) ⊆ D := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have := Finset.card_le_card hsub
        omega
      obtain ⟨x, hx⟩ := hne
      rcases Finset.mem_sdiff.mp hx with ⟨hxL, hxnotD⟩
      rcases Finset.mem_filter.mp hxL with ⟨hxX, hxdeg⟩
      refine ⟨insert x D, Finset.insert_subset hxX hDX, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hxnotD, hDcard]
      · rw [Finset.sum_insert hxnotD, Nat.choose_succ_succ, Nat.choose_one_right]
        change extDeg G X x + D.sum (extDeg G X) ≤ t + t.choose 2
        omega
  obtain ⟨D, hDX, hDcard, hDext⟩ := hgreedy Δ le_rfl
  -- Step 3: Internal degree sum over `D` vs. forest edge counts on `D` and `X`.
  have hsum_split :
      D.sum (fun x => (G.neighborFinset x ∩ X).card) + D.sum (extDeg G X) = Δ * Δ := by
    rw [← Finset.sum_add_distrib]
    calc D.sum (fun x => (G.neighborFinset x ∩ X).card + extDeg G X x)
        = D.sum (fun _ => Δ) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          have h1 : (G.neighborFinset x ∩ X).card + (G.neighborFinset x \ X).card =
              (G.neighborFinset x).card := Finset.card_inter_add_card_sdiff _ _
          rw [SimpleGraph.card_neighborFinset_eq_degree, hreg x] at h1
          exact h1
      _ = Δ * Δ := by rw [Finset.sum_const, hDcard, smul_eq_mul]
  have hsum_in :
      D.sum (fun x => (G.neighborFinset x ∩ X).card) =
        2 * (internalEdges G D).card + (crossEdges G D (X \ D)).card := by
    rw [← sum_internal_deg_eq_twice_internalEdges G D,
        ← sum_cross_deg_eq_card_crossEdges G D X, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hdisj : Disjoint (G.neighborFinset x ∩ D) (G.neighborFinset x ∩ (X \ D)) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy2).2).2 (Finset.mem_inter.mp hy1).2
    have hunion : (G.neighborFinset x ∩ D) ∪ (G.neighborFinset x ∩ (X \ D)) =
        G.neighborFinset x ∩ X := by
      ext y
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro (⟨hy, hyD⟩ | ⟨hy, hyX, _⟩)
        · exact ⟨hy, hDX hyD⟩
        · exact ⟨hy, hyX⟩
      · rintro ⟨hy, hyX⟩
        by_cases hyD : y ∈ D
        · left; exact ⟨hy, hyD⟩
        · right; exact ⟨hy, hyX, hyD⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hcross_le := card_internal_plus_cross_le G hDX
  have hXacyc : (G.induce (X : Set V)).IsAcyclic :=
    induce_isAcyclic_of_egirth G (g := Δ.choose 2 + 1) hgirth X (by omega)
  have hDacyc : (G.induce (D : Set V)).IsAcyclic :=
    induce_isAcyclic_of_egirth G (g := Δ.choose 2 + 1) hgirth D (by omega)
  have hXne : Nonempty {v : V // v ∈ X} := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
    exact ⟨⟨v, hv⟩⟩
  have hDne : Nonempty {v : V // v ∈ D} := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < D.card)
    exact ⟨⟨v, hv⟩⟩
  have hXedges : (internalEdges G X).card + 1 ≤ k := by
    rw [card_internalEdges_eq_induce]
    have h1 := isAcyclic_card_edgeFinset_add_one_le (G.induce (X : Set V)) hXacyc
    have hcardX : Fintype.card (X : Set V) = k := by simp [hX]
    omega
  have hDedges : (internalEdges G D).card + 1 ≤ Δ := by
    rw [card_internalEdges_eq_induce]
    have h1 := isAcyclic_card_edgeFinset_add_one_le (G.induce (D : Set V)) hDacyc
    have hcardD : Fintype.card (D : Set V) = Δ := by simp [hDcard]
    omega
  have hchoose := two_mul_choose_two_add Δ (by omega)
  omega

/-! ## Part 2: Explicit High-Girth `Δ`-Regular Cayley Graph -/

/-- Decidable reducedness predicate: no two adjacent letters are equal. -/
def isReduced {Δ : ℕ} : List (Fin Δ) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (a != b) && isReduced (b :: rest)

/-- All words of length at most `n` over alphabet `Fin Δ`. -/
def wordsUpTo (Δ : ℕ) : ℕ → Finset (List (Fin Δ))
  | 0 => {[]}
  | n + 1 =>
    insert [] ((wordsUpTo Δ n).biUnion (fun w => Finset.univ.image (fun i : Fin Δ => i :: w)))

lemma mem_wordsUpTo {Δ : ℕ} :
    ∀ (n : ℕ) (w : List (Fin Δ)), w ∈ wordsUpTo Δ n ↔ w.length ≤ n
  | 0, w => by
    simp only [wordsUpTo, Finset.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
  | n + 1, [] => by
    simp [wordsUpTo]
  | n + 1, i :: rest => by
    simp only [wordsUpTo, Finset.mem_insert, List.cons_ne_nil, false_or, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_univ, true_and, List.length_cons]
    constructor
    · rintro ⟨w, hw, j, heq⟩
      injection heq with _ hrest
      subst hrest
      have := (mem_wordsUpTo n w).mp hw
      omega
    · intro hlen
      refine ⟨rest, (mem_wordsUpTo n rest).mpr (by omega), i, rfl⟩

/-- Finset of all reduced words of length at most `g` over `Fin Δ`. -/
def reducedWordsFinset (Δ g : ℕ) : Finset (List (Fin Δ)) :=
  (wordsUpTo Δ g).filter (fun w => isReduced w = true)

/-- Type of reduced words of length at most `g` over `Fin Δ`. -/
abbrev ReducedWord (Δ g : ℕ) := { w : List (Fin Δ) // w ∈ reducedWordsFinset Δ g }

lemma mem_reducedWordsFinset {Δ g : ℕ} (w : List (Fin Δ)) :
    w ∈ reducedWordsFinset Δ g ↔ w.length ≤ g ∧ isReduced w = true := by
  simp [reducedWordsFinset, mem_wordsUpTo]

/-- Generator involution on raw lists: strip leading `i`, else prepend `i` if length `< g`. -/
def actWord {Δ : ℕ} (g : ℕ) (i : Fin Δ) : List (Fin Δ) → List (Fin Δ)
  | [] => [i]
  | a :: rest =>
    if a = i then rest
    else if (a :: rest).length < g then i :: a :: rest
    else a :: rest

lemma actWord_mem {Δ g : ℕ} (hg : 1 ≤ g) (i : Fin Δ) {w : List (Fin Δ)}
    (hw : w ∈ reducedWordsFinset Δ g) : actWord g i w ∈ reducedWordsFinset Δ g := by
  rw [mem_reducedWordsFinset] at hw ⊢
  rcases hw with ⟨hlen, hred⟩
  cases w with
  | nil =>
    simp only [actWord, List.length_singleton, isReduced, and_true]
    exact hg
  | cons a rest =>
    dsimp [actWord]
    split_ifs with h1 h2
    · refine ⟨by simp at hlen; omega, ?_⟩
      cases rest with
      | nil => rfl
      | cons b rest' =>
        simp only [isReduced, Bool.and_eq_true] at hred
        exact hred.2
    · refine ⟨by simpa using h2, ?_⟩
      simp only [isReduced, Bool.and_eq_true, bne_iff_ne]
      exact ⟨Ne.symm h1, hred⟩
    · exact ⟨hlen, hred⟩

lemma actWord_involutive {Δ g : ℕ} (i : Fin Δ) {w : List (Fin Δ)}
    (hw : w ∈ reducedWordsFinset Δ g) : actWord g i (actWord g i w) = w := by
  rw [mem_reducedWordsFinset] at hw
  rcases hw with ⟨hlen, hred⟩
  cases w with
  | nil =>
    simp [actWord]
  | cons a rest =>
    dsimp [actWord]
    split_ifs with h1 h2
    · subst h1
      cases rest with
      | nil => rfl
      | cons b rest' =>
        simp only [isReduced, Bool.and_eq_true, bne_iff_ne] at hred
        have hba : b ≠ a := Ne.symm hred.1
        have hlt : rest'.length + 1 < g := by simp at hlen; omega
        simp [hba, hlt]
    · simp
    · simp [h1, h2]

/-- The permutation generator `σ_i ∈ Equiv.Perm (ReducedWord Δ g)`. -/
def genPerm {Δ g : ℕ} (hg : 1 ≤ g) (i : Fin Δ) : Equiv.Perm (ReducedWord Δ g) :=
  Function.Involutive.toPerm
    (fun w => ⟨actWord g i w.1, actWord_mem hg i w.2⟩)
    (fun w => Subtype.ext (actWord_involutive i w.2))

lemma genPerm_apply_val {Δ g : ℕ} (hg : 1 ≤ g) (i : Fin Δ) (w : ReducedWord Δ g) :
    (genPerm hg i w).1 = actWord g i w.1 := rfl

lemma genPerm_mul_self {Δ g : ℕ} (hg : 1 ≤ g) (i : Fin Δ) :
    genPerm hg i * genPerm hg i = 1 :=
  Equiv.ext fun w => Subtype.ext (actWord_involutive i w.2)

/-- The empty reduced word `ε`. -/
def emptyWord (Δ g : ℕ) : ReducedWord Δ g :=
  ⟨[], (mem_reducedWordsFinset []).mpr ⟨Nat.zero_le g, rfl⟩⟩

lemma genPerm_empty_val {Δ g : ℕ} (hg : 1 ≤ g) (i : Fin Δ) :
    (genPerm hg i (emptyWord Δ g)).1 = [i] := rfl

lemma genPerm_ne_one {Δ g : ℕ} (hg : 1 ≤ g) (i : Fin Δ) :
    genPerm hg i ≠ 1 := by
  intro h
  have hval : (genPerm hg i (emptyWord Δ g)).1 = (emptyWord Δ g).1 := by
    rw [h]
    rfl
  rw [genPerm_empty_val] at hval
  exact List.cons_ne_nil i [] hval

lemma genPerm_injective {Δ g : ℕ} (hg : 1 ≤ g) :
    Function.Injective (genPerm (Δ := Δ) hg) := by
  intro i j hij
  have hval : (genPerm hg i (emptyWord Δ g)).1 = (genPerm hg j (emptyWord Δ g)).1 := by
    rw [hij]
  simp only [genPerm_empty_val, List.cons.injEq, and_true] at hval
  exact hval

lemma prod_genPerm_empty_val {Δ g : ℕ} (hg : 1 ≤ g) :
    ∀ l : List (Fin Δ), l.length ≤ g → isReduced l = true →
      ((l.map (genPerm hg)).prod (emptyWord Δ g)).1 = l
  | [], _, _ => rfl
  | i :: rest, hlen, hred => by
    have hrest_len : rest.length < g := by simp at hlen; omega
    have hrest_red : isReduced rest = true := by
      cases rest with
      | nil => rfl
      | cons b rest' =>
        simp only [isReduced, Bool.and_eq_true] at hred
        exact hred.2
    have hih := prod_genPerm_empty_val hg rest (le_of_lt hrest_len) hrest_red
    simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, genPerm_apply_val, hih]
    cases rest with
    | nil => rfl
    | cons b rest' =>
      simp only [isReduced, Bool.and_eq_true, bne_iff_ne] at hred
      have hbi : b ≠ i := Ne.symm hred.1
      have hlt' : rest'.length + 1 < g := by simpa using hrest_len
      simp [actWord, hbi, hlt']

/-- Vertex type of `2 * g` disjoint copies of the Cayley graph on `Equiv.Perm (ReducedWord Δ g)`. -/
abbrev CayleyVert (Δ g : ℕ) := Fin (2 * g) × Equiv.Perm (ReducedWord Δ g)

/-- The undirected Cayley graph on `Fin (2 * g) × Equiv.Perm (ReducedWord Δ g)` with
generators `{genPerm hg i | i : Fin Δ}`. -/
def cayleyGraph {Δ g : ℕ} (hg : 1 ≤ g) : SimpleGraph (CayleyVert Δ g) where
  Adj u v := u.1 = v.1 ∧ ∃ i : Fin Δ, v.2 = u.2 * genPerm hg i
  symm := ⟨by
    rintro u v ⟨h1, i, h2⟩
    refine ⟨h1.symm, i, ?_⟩
    rw [h2, mul_assoc, genPerm_mul_self, mul_one]⟩
  loopless := ⟨by
    rintro u ⟨_, i, h2⟩
    have h1 : (1 : Equiv.Perm (ReducedWord Δ g)) = genPerm hg i := by
      apply mul_left_cancel (a := u.2)
      simpa using h2
    exact genPerm_ne_one hg i h1.symm⟩

lemma cayleyGraph_isRegular {Δ g : ℕ} (hg : 1 ≤ g) [DecidableRel (cayleyGraph (Δ := Δ) hg).Adj] :
    (cayleyGraph (Δ := Δ) hg).IsRegularOfDegree Δ := by
  intro u
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  symm
  calc Δ = (Finset.univ : Finset (Fin Δ)).card := by simp
    _ = ((cayleyGraph hg).neighborFinset u).card := by
      refine Finset.card_bij (fun (i : Fin Δ) _ => (u.1, u.2 * genPerm hg i)) ?_ ?_ ?_
      · intro i _
        rw [SimpleGraph.mem_neighborFinset]
        exact ⟨rfl, i, rfl⟩
      · intro i _ j _ heq
        have h2 : u.2 * genPerm hg i = u.2 * genPerm hg j := congrArg Prod.snd heq
        exact genPerm_injective hg (mul_left_cancel h2)
      · intro v hv
        rw [SimpleGraph.mem_neighborFinset] at hv
        rcases hv with ⟨h1, i, h2⟩
        refine ⟨i, Finset.mem_univ _, ?_⟩
        exact Prod.ext h1 h2.symm

/-- Extract the word of generator indices traversed by a walk in `cayleyGraph`. -/
noncomputable def walkWord {Δ g : ℕ} {hg : 1 ≤ g} :
    ∀ {u v : CayleyVert Δ g}, (cayleyGraph hg).Walk u v → List (Fin Δ)
  | _, _, .nil => []
  | _, _, .cons h p => Classical.choose h.2 :: walkWord p

private lemma walkWord_length {Δ g : ℕ} {hg : 1 ≤ g} :
    ∀ {u v : CayleyVert Δ g} (p : (cayleyGraph hg).Walk u v), (walkWord p).length = p.length
  | _, _, .nil => rfl
  | _, _, .cons _ p => by simp [walkWord, walkWord_length p]

private lemma walkWord_prod {Δ g : ℕ} {hg : 1 ≤ g} :
    ∀ {u v : CayleyVert Δ g} (p : (cayleyGraph hg).Walk u v),
      v.2 = u.2 * ((walkWord p).map (genPerm hg)).prod
  | _, _, .nil => by simp [walkWord]
  | _, _, .cons h p => by
    have hstep := Classical.choose_spec h.2
    have hih := walkWord_prod p
    simp only [walkWord, List.map_cons, List.prod_cons]
    calc _ = _ * ((walkWord p).map (genPerm hg)).prod := hih
      _ = (_ * genPerm hg (Classical.choose h.2)) * ((walkWord p).map (genPerm hg)).prod :=
          congrArg (· * _) hstep
      _ = _ := mul_assoc _ _ _

private lemma walkWord_isReduced_of_isTrail {Δ g : ℕ} {hg : 1 ≤ g} :
    ∀ {u v : CayleyVert Δ g} (p : (cayleyGraph hg).Walk u v),
      p.IsTrail → isReduced (walkWord p) = true
  | _, _, .nil, _ => rfl
  | _, _, .cons _ .nil, _ => rfl
  | u, _, .cons (v := w) h₁ (.cons (v := z) h₂ p''), htrail => by
    have hnodup : (s(u, w) :: s(w, z) :: p''.edges).Nodup := by
      simpa [SimpleGraph.Walk.edges_cons] using htrail.edges_nodup
    have htrail' : (SimpleGraph.Walk.cons h₂ p'').IsTrail :=
      ⟨(List.nodup_cons.mp hnodup).2⟩
    have hih := walkWord_isReduced_of_isTrail (.cons h₂ p'') htrail'
    have hne_edge : s(u, w) ≠ s(w, z) := by
      have hnotmem := (List.nodup_cons.mp hnodup).1
      intro heq
      exact hnotmem (heq ▸ List.mem_cons_self)
    have hij : Classical.choose h₁.2 ≠ Classical.choose h₂.2 := by
      intro heq
      have hstep1 : w.2 = u.2 * genPerm hg (Classical.choose h₁.2) := Classical.choose_spec h₁.2
      have hstep2 : z.2 = w.2 * genPerm hg (Classical.choose h₂.2) := Classical.choose_spec h₂.2
      have h2eq : z.2 = u.2 := by
        calc z.2 = w.2 * genPerm hg (Classical.choose h₂.2) := hstep2
          _ = w.2 * genPerm hg (Classical.choose h₁.2) := by rw [heq]
          _ = (u.2 * genPerm hg (Classical.choose h₁.2)) * genPerm hg (Classical.choose h₁.2) :=
              congrArg (· * _) hstep1
          _ = u.2 * (genPerm hg (Classical.choose h₁.2) * genPerm hg (Classical.choose h₁.2)) :=
              mul_assoc _ _ _
          _ = u.2 * 1 := by rw [genPerm_mul_self]
          _ = u.2 := mul_one _
      have h1eq : z.1 = u.1 := h₂.1.symm.trans h₁.1.symm
      have hzu : z = u := Prod.ext h1eq h2eq
      exact hne_edge (by rw [hzu, Sym2.eq_swap])
    simp only [walkWord, isReduced, Bool.and_eq_true, bne_iff_ne]
    exact ⟨hij, hih⟩

lemma cayleyGraph_egirth {Δ g : ℕ} (hg : 1 ≤ g) :
    ((g + 1 : ℕ) : ℕ∞) ≤ (cayleyGraph (Δ := Δ) hg).egirth := by
  rw [SimpleGraph.le_egirth]
  intro u p hp
  have hlen_gt : g + 1 ≤ p.length := by
    by_contra hlt
    have hle : p.length ≤ g := by omega
    let l := walkWord p
    have hl_len : l.length ≤ g := by rw [walkWord_length]; exact hle
    have hl_red : isReduced l = true := walkWord_isReduced_of_isTrail p hp.isTrail
    have hprod_eq : u.2 = u.2 * (l.map (genPerm hg)).prod := walkWord_prod p
    have hprod_one : (l.map (genPerm hg)).prod = 1 := by
      apply mul_left_cancel (a := u.2)
      simpa using hprod_eq.symm
    have hl_empty : l = [] := by
      have h1 := prod_genPerm_empty_val hg l hl_len hl_red
      rw [hprod_one] at h1
      simpa [emptyWord] using h1.symm
    have hp_zero : p.length = 0 := by
      rw [← walkWord_length p]
      change l.length = 0
      rw [hl_empty]
      rfl
    have h3 : 3 ≤ p.length := hp.three_le_length
    omega
  exact_mod_cast hlen_gt

/-- **Theorem 3(a3)**: For every `Δ ≥ 2`, there is a finite `Δ`-regular graph on `Fin n`
with `egirth ≥ \binom{Δ}{2} + 2` and `n ≥ 2 (\binom{Δ}{2} + 1)` admitting an exterior
obstruction for all `1 ≤ k ≤ \binom{Δ}{2} + 1`. -/
theorem high_girth_barrier (Δ : ℕ) (hΔ : 2 ≤ Δ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.IsRegularOfDegree Δ ∧
      ((Δ.choose 2 + 2 : ℕ) : ℕ∞) ≤ G.egirth ∧
      2 * (Δ.choose 2 + 1) ≤ n ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ Δ.choose 2 + 1 →
        HasExteriorObstruction G k := by
  classical
  let g : ℕ := Δ.choose 2 + 1
  have hg : 1 ≤ g := by omega
  let G₀ : SimpleGraph (CayleyVert Δ g) := cayleyGraph hg
  let n : ℕ := Fintype.card (CayleyVert Δ g)
  let e : CayleyVert Δ g ≃ Fin n := Fintype.equivFin (CayleyVert Δ g)
  let G : SimpleGraph (Fin n) := G₀.map e.toEmbedding
  let iso : G₀ ≃g G := SimpleGraph.Iso.map e G₀
  let decG : DecidableRel G.Adj := Classical.decRel G.Adj
  refine ⟨n, G, decG, ?_, ?_, ?_, ?_⟩
  · intro w
    have hdeg_eq : G.degree w = G₀.degree (iso.symm w) := by
      simp [SimpleGraph.Iso.degree_eq]
    rw [hdeg_eq]
    exact cayleyGraph_isRegular hg (iso.symm w)
  · rw [← iso.egirth_eq]
    have hcast : ((Δ.choose 2 + 2 : ℕ) : ℕ∞) = ((g + 1 : ℕ) : ℕ∞) := by
      congr 1
    rw [hcast]
    exact cayleyGraph_egirth (Δ := Δ) hg
  · have hcard : n = (2 * g) * Fintype.card (Equiv.Perm (ReducedWord Δ g)) := by
      simp [n]
    have hpos : 1 ≤ Fintype.card (Equiv.Perm (ReducedWord Δ g)) :=
      Fintype.card_pos_iff.mpr ⟨1⟩
    have hmul : 2 * g * 1 ≤ 2 * g * Fintype.card (Equiv.Perm (ReducedWord Δ g)) :=
      Nat.mul_le_mul_left (2 * g) hpos
    rw [hcard]
    simpa [g] using hmul
  · have hreg : G.IsRegularOfDegree Δ := by
      intro w
      have hdeg_eq : G.degree w = G₀.degree (iso.symm w) := by
        simp [SimpleGraph.Iso.degree_eq]
      rw [hdeg_eq]
      exact cayleyGraph_isRegular hg (iso.symm w)
    have hgirth : ((Δ.choose 2 + 2 : ℕ) : ℕ∞) ≤ G.egirth := by
      rw [← iso.egirth_eq]
      have hcast : ((Δ.choose 2 + 2 : ℕ) : ℕ∞) = ((g + 1 : ℕ) : ℕ∞) := by
        congr 1
      rw [hcast]
      exact cayleyGraph_egirth (Δ := Δ) hg
    intro k hk1 hkg
    exact high_girth_exterior_obstruction G hΔ hk1 hkg hreg hgirth

end LinearDP.BarriersAndInvolution
