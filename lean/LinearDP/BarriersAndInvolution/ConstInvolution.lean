module

public import LinearDP.SpecGate
public import LinearDP.Contracts
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
# Constant-Involution Dense Endpoint (Theorem 3(b))

Every graph `G` on `n ≥ 1` vertices with `2 * G.maxDegree < n` has minimum degree
at least `⌊n / 2⌋` in its complement `Gᶜ`, hence `Gᶜ` contains a matching `M` of
cardinality at least `⌊n / 2⌋` (proved directly via maximum-matching augmentation).
Placing each transposed pair `{c, τ c}` of the involution `τ` onto a distinct edge
of `M` (a non-edge of `G`) and its fixed points bijectively onto the remaining
vertices produces an injective `H`-coloring.
-/

namespace LinearDP.BarriersAndInvolution

open LinearDP.SpecGate

/-- A matching in a simple graph `K`: a finite set of pairwise vertex-disjoint edges of `K`. -/
def IsMatching {V : Type*} [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) [DecidableRel K.Adj] (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, e ∈ K.edgeFinset) ∧
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, ∀ v : V, v ∈ e₁ → v ∈ e₂ → e₁ = e₂)

/-- The set of vertices incident to at least one edge of `M`. -/
def covered {V : Type*} [Fintype V] [DecidableEq V] (M : Finset (Sym2 V)) : Finset V :=
  Finset.univ.filter (fun v => ∃ e ∈ M, v ∈ e)

lemma IsMatching.subset {V : Type*} [Fintype V] [DecidableEq V]
    {K : SimpleGraph V} [DecidableRel K.Adj] {M₀ M : Finset (Sym2 V)}
    (hM : IsMatching K M) (hsub : M₀ ⊆ M) : IsMatching K M₀ :=
  ⟨fun e he => hM.1 e (hsub he),
   fun e₁ he₁ e₂ he₂ v hv₁ hv₂ => hM.2 e₁ (hsub he₁) e₂ (hsub he₂) v hv₁ hv₂⟩

lemma card_covered_eq_two_mul {V : Type*} [Fintype V] [DecidableEq V]
    {K : SimpleGraph V} [DecidableRel K.Adj] {M : Finset (Sym2 V)}
    (hM : IsMatching K M) : (covered M).card = 2 * M.card := by
  induction M using Finset.induction_on with
  | empty =>
    simp [covered]
  | @insert e s he ih =>
    have hs : IsMatching K s := hM.subset (Finset.subset_insert e s)
    have hih := ih hs
    have hedge : e ∈ K.edgeFinset := hM.1 e (Finset.mem_insert_self e s)
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : K.Adj x y := (K.mem_edgeFinset).mp hedge
      have hxy : x ≠ y := K.ne_of_adj hadj
      have hxnot : x ∉ covered s := by
        intro hx
        rcases (Finset.mem_filter.mp hx).2 with ⟨e', he', hxe'⟩
        have heq : s(x, y) = e' :=
          hM.2 s(x, y) (Finset.mem_insert_self _ s) e' (Finset.mem_insert_of_mem he')
            x (Sym2.mem_mk_left x y) hxe'
        exact he (heq ▸ he')
      have hynot : y ∉ covered s := by
        intro hy
        rcases (Finset.mem_filter.mp hy).2 with ⟨e', he', hye'⟩
        have heq : s(x, y) = e' :=
          hM.2 s(x, y) (Finset.mem_insert_self _ s) e' (Finset.mem_insert_of_mem he')
            y (Sym2.mem_mk_right x y) hye'
        exact he (heq ▸ he')
      have hcov : covered (insert s(x, y) s) = insert x (insert y (covered s)) := by
        ext v
        simp only [covered, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨e', rfl | he', hve'⟩
          · rcases Sym2.mem_iff.mp hve' with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr ⟨e', he', hve'⟩)
        · rintro (rfl | rfl | ⟨e', he', hve'⟩)
          · exact ⟨s(v, y), Or.inl rfl, Sym2.mem_mk_left v y⟩
          · exact ⟨s(x, v), Or.inl rfl, Sym2.mem_mk_right x v⟩
          · exact ⟨e', Or.inr he', hve'⟩
      have hxnot' : x ∉ insert y (covered s) := by
        simp [Finset.mem_insert, hxy, hxnot]
      rw [hcov, Finset.card_insert_of_notMem hxnot', Finset.card_insert_of_notMem hynot,
        Finset.card_insert_of_notMem he, hih]
      omega

/-- Direct maximum-matching augmentation proof: if every vertex of `K` on `Fin n`
has degree at least `n / 2`, then `K` has a matching of size at least `n / 2`. -/
theorem exists_matching_card_ge {n : ℕ} (K : SimpleGraph (Fin n)) [DecidableRel K.Adj]
    (hmin : ∀ v : Fin n, n / 2 ≤ K.degree v) :
    ∃ M : Finset (Sym2 (Fin n)), IsMatching K M ∧ n / 2 ≤ M.card := by
  classical
  let allMatch : Finset (Finset (Sym2 (Fin n))) := Finset.univ.filter (IsMatching K)
  have hne : allMatch.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact ⟨fun _ h => False.elim (Finset.notMem_empty _ h),
           fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image allMatch Finset.card hne
  have hM : IsMatching K M := (Finset.mem_filter.mp hM_mem).2
  have hmax : ∀ M' : Finset (Sym2 (Fin n)), IsMatching K M' → M'.card ≤ M.card :=
    fun M' hM' => hM_max M' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM'⟩)
  refine ⟨M, hM, ?_⟩
  by_contra hlt
  have hM_lt : M.card < n / 2 := Nat.lt_of_not_ge hlt
  have hcov_card : (covered M).card = 2 * M.card := card_covered_eq_two_mul hM
  have huncov_card : 2 ≤ (Finset.univ \ covered M).card := by
    have hsub : covered M ⊆ Finset.univ := Finset.subset_univ _
    have hsdiff := Finset.card_sdiff_of_subset hsub
    have huniv : (Finset.univ : Finset (Fin n)).card = n := by simp
    omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ covered M).card)
  have hunot : u ∉ covered M := (Finset.mem_sdiff.mp hu).2
  have hvnot : v ∉ covered M := (Finset.mem_sdiff.mp hv).2
  -- Every neighbor of an uncovered vertex must be covered by `M`.
  have hnhd_sub : ∀ z : Fin n, z ∉ covered M → K.neighborFinset z ⊆ covered M := by
    intro z hz w hw
    by_contra hwnot
    have hadj : K.Adj z w := (K.mem_neighborFinset z w).mp hw
    have hnotM : s(z, w) ∉ M := fun hm => hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s(z, w), hm, Sym2.mem_mk_left z w⟩)
    have hM' : IsMatching K (insert s(z, w) M) := by
      refine ⟨?_, ?_⟩
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | heM
        · exact (K.mem_edgeFinset).mpr hadj
        · exact hM.1 e heM
      · intro e₁ he₁ e₂ he₂ a ha₁ ha₂
        rcases Finset.mem_insert.mp he₁ with rfl | he₁M <;>
        rcases Finset.mem_insert.mp he₂ with rfl | he₂M
        · rfl
        · exfalso
          rcases Sym2.mem_iff.mp ha₁ with rfl | rfl
          · exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e₂, he₂M, ha₂⟩)
          · exact hwnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e₂, he₂M, ha₂⟩)
        · exfalso
          rcases Sym2.mem_iff.mp ha₂ with rfl | rfl
          · exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e₁, he₁M, ha₁⟩)
          · exact hwnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e₁, he₁M, ha₁⟩)
        · exact hM.2 e₁ he₁M e₂ he₂M a ha₁ ha₂
    have hle := hmax (insert s(z, w) M) hM'
    rw [Finset.card_insert_of_notMem hnotM] at hle
    omega
  -- No matched edge `s(x, y) ∈ M` can have `K.Adj u x` and `K.Adj v y`.
  have hno_aug : ∀ x y : Fin n, s(x, y) ∈ M → ¬ (K.Adj u x ∧ K.Adj v y) := by
    rintro x y he ⟨hux, hvy⟩
    have hedge : s(x, y) ∈ K.edgeFinset := hM.1 s(x, y) he
    have hxy : x ≠ y := K.ne_of_adj ((K.mem_edgeFinset).mp hedge)
    have hx_cov : x ∈ covered M :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, s(x, y), he, Sym2.mem_mk_left x y⟩
    have hy_cov : y ∈ covered M :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, s(x, y), he, Sym2.mem_mk_right x y⟩
    have hux_ne : u ≠ x := fun h => hunot (h ▸ hx_cov)
    have huy_ne : u ≠ y := fun h => hunot (h ▸ hy_cov)
    have hvx_ne : v ≠ x := fun h => hvnot (h ▸ hx_cov)
    have hvy_ne : v ≠ y := fun h => hvnot (h ▸ hy_cov)
    let M₀ := M.erase s(x, y)
    have hux_notM₀ : s(u, x) ∉ M₀ := fun hm =>
      hunot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s(u, x), Finset.mem_of_mem_erase hm, Sym2.mem_mk_left u x⟩)
    have hvy_notM₀ : s(v, y) ∉ M₀ := fun hm =>
      hvnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s(v, y), Finset.mem_of_mem_erase hm, Sym2.mem_mk_left v y⟩)
    have hne_new : s(u, x) ≠ s(v, y) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact huv h1
      · exact huy_ne h1
    let M' := insert s(u, x) (insert s(v, y) M₀)
    have hdisj_er : ∀ e' ∈ M₀, ∀ a : Fin n, a ∈ e' → a ≠ u ∧ a ≠ v ∧ a ≠ x ∧ a ≠ y := by
      intro e' he' a ha
      have he'M : e' ∈ M := Finset.mem_of_mem_erase he'
      have he'ne : e' ≠ s(x, y) := Finset.ne_of_mem_erase he'
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h; subst h; exact hunot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e', he'M, ha⟩)
      · intro h; subst h; exact hvnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e', he'M, ha⟩)
      · intro h; exact he'ne (hM.2 e' he'M s(x, y) he a ha (h ▸ Sym2.mem_mk_left x y))
      · intro h; exact he'ne (hM.2 e' he'M s(x, y) he a ha (h ▸ Sym2.mem_mk_right x y))
    have hM' : IsMatching K M' := by
      refine ⟨?_, ?_⟩
      · intro e' he'
        rcases Finset.mem_insert.mp he' with rfl | he'
        · exact (K.mem_edgeFinset).mpr hux
        · rcases Finset.mem_insert.mp he' with rfl | he'
          · exact (K.mem_edgeFinset).mpr hvy
          · exact hM.1 e' (Finset.mem_of_mem_erase he')
      · intro e₁ he₁ e₂ he₂ a ha₁ ha₂
        rcases Finset.mem_insert.mp he₁ with rfl | he₁
        · rcases Finset.mem_insert.mp he₂ with rfl | he₂
          · rfl
          · rcases Finset.mem_insert.mp he₂ with rfl | he₂
            · exfalso
              rcases Sym2.mem_iff.mp ha₁ with rfl | rfl <;>
              rcases Sym2.mem_iff.mp ha₂ with h | h
              · exact huv h
              · exact huy_ne h
              · exact hvx_ne h.symm
              · exact hxy h
            · exfalso
              have hdis := hdisj_er e₂ he₂ a ha₂
              rcases Sym2.mem_iff.mp ha₁ with rfl | rfl
              · exact hdis.1 rfl
              · exact hdis.2.2.1 rfl
        · rcases Finset.mem_insert.mp he₁ with rfl | he₁
          · rcases Finset.mem_insert.mp he₂ with rfl | he₂
            · exfalso
              rcases Sym2.mem_iff.mp ha₁ with rfl | rfl <;>
              rcases Sym2.mem_iff.mp ha₂ with h | h
              · exact huv h.symm
              · exact hvx_ne h
              · exact huy_ne h.symm
              · exact hxy h.symm
            · rcases Finset.mem_insert.mp he₂ with rfl | he₂
              · rfl
              · exfalso
                have hdis := hdisj_er e₂ he₂ a ha₂
                rcases Sym2.mem_iff.mp ha₁ with rfl | rfl
                · exact hdis.2.1 rfl
                · exact hdis.2.2.2 rfl
          · rcases Finset.mem_insert.mp he₂ with rfl | he₂
            · exfalso
              have hdis := hdisj_er e₁ he₁ a ha₁
              rcases Sym2.mem_iff.mp ha₂ with rfl | rfl
              · exact hdis.1 rfl
              · exact hdis.2.2.1 rfl
            · rcases Finset.mem_insert.mp he₂ with rfl | he₂
              · exfalso
                have hdis := hdisj_er e₁ he₁ a ha₁
                rcases Sym2.mem_iff.mp ha₂ with rfl | rfl
                · exact hdis.2.1 rfl
                · exact hdis.2.2.2 rfl
              · exact hM.2 e₁ (Finset.mem_of_mem_erase he₁) e₂ (Finset.mem_of_mem_erase he₂) a ha₁ ha₂
    have hcard' : M'.card = M.card + 1 := by
      have hnot_ins : s(u, x) ∉ insert s(v, y) M₀ := by
        simp [Finset.mem_insert, hne_new, hux_notM₀]
      rw [Finset.card_insert_of_notMem hnot_ins, Finset.card_insert_of_notMem hvy_notM₀,
        Finset.card_erase_of_mem he]
      have hMpos : 1 ≤ M.card := Finset.card_pos.mpr ⟨s(x, y), he⟩
      omega
    have hle := hmax M' hM'
    omega
  -- Sum degrees of `u` and `v` edge by edge over `M`.
  have hdeg_sum : ∀ z : Fin n, z ∉ covered M →
      K.degree z = M.sum (fun e => ((K.neighborFinset z).filter (fun w => w ∈ e)).card) := by
    intro z hz
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hEq : K.neighborFinset z = M.biUnion (fun e => (K.neighborFinset z).filter (fun w => w ∈ e)) := by
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hw
        have hwcov : w ∈ covered M := hnhd_sub z hz hw
        rcases (Finset.mem_filter.mp hwcov).2 with ⟨e, heM, hwe⟩
        exact ⟨e, heM, hw, hwe⟩
      · rintro ⟨_, _, hw, _⟩
        exact hw
    conv_lhs => rw [hEq]
    rw [Finset.card_biUnion]
    intro e₁ he₁ e₂ he₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    exact hne (hM.2 e₁ he₁ e₂ he₂ w (Finset.mem_filter.mp hw₁).2 (Finset.mem_filter.mp hw₂).2)
  have hedge_bound : ∀ e ∈ M,
      ((K.neighborFinset u).filter (fun w => w ∈ e)).card +
      ((K.neighborFinset v).filter (fun w => w ∈ e)).card ≤ 2 := by
    intro e he
    have hedge : e ∈ K.edgeFinset := hM.1 e he
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : x ≠ y := K.ne_of_adj ((K.mem_edgeFinset).mp hedge)
      have hcount : ∀ z : Fin n,
          ((K.neighborFinset z).filter (fun w => w ∈ s(x, y))).card =
            (if K.Adj z x then 1 else 0) + (if K.Adj z y then 1 else 0) := by
        intro z
        have hEq : (K.neighborFinset z).filter (fun w => w ∈ s(x, y)) =
            (if K.Adj z x then {x} else ∅) ∪ (if K.Adj z y then {y} else ∅) := by
          ext w
          simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Sym2.mem_iff,
            Finset.mem_union]
          constructor
          · rintro ⟨hadj, rfl | rfl⟩
            · left; simp [hadj]
            · right; simp [hadj]
          · rintro (h | h)
            · split_ifs at h with hadj
              · rw [Finset.mem_singleton.mp h]; exact ⟨hadj, Or.inl rfl⟩
              · exact False.elim (Finset.notMem_empty _ h)
            · split_ifs at h with hadj
              · rw [Finset.mem_singleton.mp h]; exact ⟨hadj, Or.inr rfl⟩
              · exact False.elim (Finset.notMem_empty _ h)
        have hdisj : Disjoint (if K.Adj z x then ({x} : Finset (Fin n)) else ∅)
            (if K.Adj z y then {y} else ∅) := by
          split_ifs <;> simp [hxy]
        rw [hEq, Finset.card_union_of_disjoint hdisj]
        split_ifs <;> simp
      rw [hcount u, hcount v]
      have h1 : ¬ (K.Adj u x ∧ K.Adj v y) := hno_aug x y he
      have h2 : ¬ (K.Adj u y ∧ K.Adj v x) := hno_aug y x (by simpa [Sym2.eq_swap] using he)
      by_cases hux : K.Adj u x <;> by_cases huy : K.Adj u y <;>
      by_cases hvx : K.Adj v x <;> by_cases hvy : K.Adj v y <;> simp_all
  have hsum_le : K.degree u + K.degree v ≤ 2 * M.card := by
    rw [hdeg_sum u hunot, hdeg_sum v hvnot, ← Finset.sum_add_distrib]
    calc M.sum (fun e => ((K.neighborFinset u).filter (fun w => w ∈ e)).card +
            ((K.neighborFinset v).filter (fun w => w ∈ e)).card)
        ≤ M.sum (fun _ => 2) := Finset.sum_le_sum hedge_bound
      _ = 2 * M.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hu_min := hmin u
  have hv_min := hmin v
  omega

/-- **Theorem 3(b)**: Every graph on `Fin n` (`1 ≤ n`) with `2 * G.maxDegree < n` admits
an injective `H`-coloring for every plain `n`-cover whose matchings all lie in a single
involution `τ : Fin n → Fin n`. -/
theorem const_involution_coloring
    (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : KCover G (Fin n) n)
    (hn : 1 ≤ n)
    (hdeg : 2 * G.maxDegree < n)
    (_hplain : H.IsPlain)
    (hinv : ∃ τ : Fin n → Fin n, Function.Involutive τ ∧ ∀ u v a b, H.bad u v a b → b = τ a) :
    ∃ f : Fin n → Fin n, H.IsInjectiveColoring f := by
  classical
  rcases hinv with ⟨τ, hτ_inv, hτ_bad⟩
  -- Every vertex list has size `n = |Fin n|`, so it equals `Finset.univ`.
  have hlist_univ : ∀ v : Fin n, H.list v = Finset.univ := by
    intro v
    exact Finset.eq_univ_of_card (H.list v) (by simpa using H.list_card v)
  -- The complement `Gᶜ` has minimum degree at least `n / 2`.
  have hcompl_deg : ∀ v : Fin n, n / 2 ≤ Gᶜ.degree v := by
    intro v
    have hdisj : Disjoint (G.neighborFinset v) (Gᶜ.neighborFinset v) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rw [SimpleGraph.mem_neighborFinset] at hw1 hw2
      exact hw2.2 hw1
    have hunion : G.neighborFinset v ∪ Gᶜ.neighborFinset v = Finset.univ.erase v := by
      ext w
      simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj,
        Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro (hadj | ⟨hne, _⟩)
        · exact (G.ne_of_adj hadj).symm
        · exact hne.symm
      · intro hne
        by_cases hadj : G.Adj v w
        · exact Or.inl hadj
        · exact Or.inr ⟨hne.symm, hadj⟩
    have hcard_sum : G.degree v + Gᶜ.degree v = n - 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
        ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ v)]
      simp
    have hle_max : G.degree v ≤ G.maxDegree := G.degree_le_maxDegree v
    omega
  obtain ⟨M, hM, hM_card⟩ := exists_matching_card_ge Gᶜ hcompl_deg
  -- Partition colors `Fin n` into lower transposed ends `A`, upper ends `B`, and fixed points `F`.
  let A : Finset (Fin n) := Finset.univ.filter (fun c => c < τ c)
  let B : Finset (Fin n) := Finset.univ.filter (fun c => τ c < c)
  let F : Finset (Fin n) := Finset.univ.filter (fun c => τ c = c)
  have hAB_card : B.card = A.card := by
    refine Finset.card_bij (fun c _ => τ c) ?_ ?_ ?_
    · intro c hc
      have hlt : τ c < c := (Finset.mem_filter.mp hc).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hτ_inv c] using hlt⟩
    · intro c₁ _ c₂ _ heq
      exact hτ_inv.injective heq
    · intro c hc
      have hlt : c < τ c := (Finset.mem_filter.mp hc).2
      refine ⟨τ c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hτ_inv c⟩
      simpa [hτ_inv c] using hlt
  have hpart_card : 2 * A.card + F.card = n := by
    have hdisjAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro c hcA hcB
      have h1 : c < τ c := (Finset.mem_filter.mp hcA).2
      have h2 : τ c < c := (Finset.mem_filter.mp hcB).2
      exact lt_asymm h1 h2
    have hdisjABF : Disjoint (A ∪ B) F := by
      rw [Finset.disjoint_left]
      intro c hcAB hcF
      have heq : τ c = c := (Finset.mem_filter.mp hcF).2
      rcases Finset.mem_union.mp hcAB with hcA | hcB
      · have hlt : c < τ c := (Finset.mem_filter.mp hcA).2
        rw [heq] at hlt
        exact lt_irrefl c hlt
      · have hlt : τ c < c := (Finset.mem_filter.mp hcB).2
        rw [heq] at hlt
        exact lt_irrefl c hlt
    have hunion : (A ∪ B) ∪ F = Finset.univ := by
      ext c
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A, B, F]
      rcases lt_trichotomy c (τ c) with hlt | heq | hgt
      · exact Or.inl (Or.inl hlt)
      · exact Or.inr heq.symm
      · exact Or.inl (Or.inr hgt)
    have hsum : A.card + B.card + F.card = n := by
      rw [← Finset.card_union_of_disjoint hdisjAB, ← Finset.card_union_of_disjoint hdisjABF,
        hunion]
      simp
    omega
  -- Choose `A.card` edges `M₀ ⊆ M` and biject `A ≃ M₀`.
  obtain ⟨M₀, hM₀_sub, hM₀_card⟩ := Finset.exists_subset_card_eq (by omega : A.card ≤ M.card)
  have hM₀ : IsMatching Gᶜ M₀ := hM.subset hM₀_sub
  let φ : A ≃ M₀ :=
    (Fintype.equivFin A).trans
      ((finCongr (by simp [hM₀_card])).trans (Fintype.equivFin M₀).symm)
  -- Pick ordered endpoints `(end1 e, end2 e)` for each matching edge `e ∈ M₀`.
  have hends : ∀ e : M₀, ∃ p : Fin n × Fin n, s(p.1, p.2) = e.1 ∧ p.1 ≠ p.2 ∧ Gᶜ.Adj p.1 p.2 := by
    intro e
    have hedge : e.1 ∈ Gᶜ.edgeFinset := hM₀.1 e.1 e.2
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : Gᶜ.Adj x y := (Gᶜ.mem_edgeFinset).mp hedge
      exact ⟨(x, y), rfl, Gᶜ.ne_of_adj hadj, hadj⟩
  choose endPair hend_eq hend_ne hend_adj using hends
  -- Biject fixed points `F` with uncovered vertices `Finset.univ \ covered M₀`.
  let U : Finset (Fin n) := Finset.univ \ covered M₀
  have hU_card : U.card = F.card := by
    have hcov : (covered M₀).card = 2 * M₀.card := card_covered_eq_two_mul hM₀
    have hsdiff := Finset.card_sdiff_of_subset (Finset.subset_univ (covered M₀))
    have huniv : (Finset.univ : Finset (Fin n)).card = n := by simp
    dsimp [U]
    omega
  let ψ : F ≃ U :=
    (Fintype.equivFin F).trans
      ((finCongr (by simp [hU_card])).trans (Fintype.equivFin U).symm)
  -- Define `g : Color → Vertex` placing transposed pairs onto matching edges and fixed points onto `U`.
  let g : Fin n → Fin n := fun c =>
    if h1 : c < τ c then
      (endPair (φ ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩)).1
    else if h2 : τ c < c then
      (endPair (φ ⟨τ c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hτ_inv c] using h2⟩⟩)).2
    else
      (ψ ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rcases lt_trichotomy c (τ c) with hlt | heq | hgt
        · exact False.elim (h1 hlt)
        · exact heq.symm
        · exact False.elim (h2 hgt)⟩⟩).1
  have hend1_mem : ∀ e : M₀, (endPair e).1 ∈ e.1 := fun e => by
    rw [← hend_eq e]; exact Sym2.mem_mk_left _ _
  have hend2_mem : ∀ e : M₀, (endPair e).2 ∈ e.1 := fun e => by
    rw [← hend_eq e]; exact Sym2.mem_mk_right _ _
  have hend1_cov : ∀ e : M₀, (endPair e).1 ∈ covered M₀ := fun e =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.1, e.2, hend1_mem e⟩
  have hend2_cov : ∀ e : M₀, (endPair e).2 ∈ covered M₀ := fun e =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.1, e.2, hend2_mem e⟩
  have hψ_not_cov : ∀ c : F, (ψ c).1 ∉ covered M₀ := fun c =>
    (Finset.mem_sdiff.mp (ψ c).2).2
  -- Prove `g` is injective, hence a bijection `Fin n ≃ Fin n`.
  have hg_inj : Function.Injective g := by
    intro c₁ c₂ heq
    dsimp only [g] at heq
    split_ifs at heq with h1a h2a h1b h2b h1c h2c
    · -- both in `A`
      have he_eq : (φ ⟨c₁, _⟩).1 = (φ ⟨c₂, _⟩).1 :=
        hM₀.2 _ (φ _).2 _ (φ _).2 _ (hend1_mem _) (heq.symm ▸ hend1_mem _)
      have hsub := φ.injective (Subtype.ext he_eq)
      exact congrArg Subtype.val hsub
    · -- `c₁ ∈ A`, `c₂ ∈ B`: impossible since endpoints of matching edges are distinct
      exfalso
      have he_eq : (φ ⟨c₁, _⟩).1 = (φ ⟨τ c₂, _⟩).1 :=
        hM₀.2 _ (φ _).2 _ (φ _).2 _ (hend1_mem _) (heq.symm ▸ hend2_mem _)
      have he_sub : φ ⟨c₁, _⟩ = φ ⟨τ c₂, _⟩ := Subtype.ext he_eq
      rw [he_sub] at heq
      exact hend_ne _ heq
    · -- `c₁ ∈ A`, `c₂ ∈ F`: impossible since `end1 ∈ covered M₀` and `ψ c₂ ∉ covered M₀`
      exfalso
      exact hψ_not_cov _ (heq ▸ hend1_cov _)
    · -- `c₁ ∈ B`, `c₂ ∈ A`: impossible
      exfalso
      have he_eq : (φ ⟨τ c₁, _⟩).1 = (φ ⟨c₂, _⟩).1 :=
        hM₀.2 _ (φ _).2 _ (φ _).2 _ (hend2_mem _) (heq.symm ▸ hend1_mem _)
      have he_sub : φ ⟨τ c₁, _⟩ = φ ⟨c₂, _⟩ := Subtype.ext he_eq
      rw [he_sub] at heq
      exact hend_ne _ heq.symm
    · -- both in `B`
      have he_eq : (φ ⟨τ c₁, _⟩).1 = (φ ⟨τ c₂, _⟩).1 :=
        hM₀.2 _ (φ _).2 _ (φ _).2 _ (hend2_mem _) (heq.symm ▸ hend2_mem _)
      have hsub := φ.injective (Subtype.ext he_eq)
      exact hτ_inv.injective (congrArg Subtype.val hsub)
    · -- `c₁ ∈ B`, `c₂ ∈ F`: impossible
      exfalso
      exact hψ_not_cov _ (heq ▸ hend2_cov _)
    · -- `c₁ ∈ F`, `c₂ ∈ A`: impossible
      exfalso
      exact hψ_not_cov _ (heq.symm ▸ hend1_cov _)
    · -- `c₁ ∈ F`, `c₂ ∈ B`: impossible
      exfalso
      exact hψ_not_cov _ (heq.symm ▸ hend2_cov _)
    · -- both in `F`
      exact congrArg Subtype.val (ψ.injective (Subtype.ext heq))
  let e_col : Fin n ≃ Fin n := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  let f : Fin n → Fin n := e_col.symm
  have hgf : ∀ v : Fin n, g (f v) = v := fun v => e_col.apply_symm_apply v
  refine ⟨f, ⟨fun v => by rw [hlist_univ v]; exact Finset.mem_univ _, ?_⟩, e_col.symm.injective⟩
  intro u v huv hbad
  have hfv : f v = τ (f u) := hτ_bad u v (f u) (f v) hbad
  let c : Fin n := f u
  have hu_eq : u = g c := (hgf u).symm
  have hv_eq : v = g (τ c) := by
    calc v = g (f v) := (hgf v).symm
      _ = g (τ c) := by rw [hfv]
  rcases lt_trichotomy c (τ c) with hlt | heq | hgt
  · have hnotlt : ¬ (τ c < τ (τ c)) := by
      rw [hτ_inv c]
      exact lt_asymm hlt
    have hgt' : τ (τ c) < τ c := by
      rw [hτ_inv c]
      exact hlt
    have hu1 : g c = (endPair (φ ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩)).1 := by
      simp [g, hlt]
    have hv2 : g (τ c) = (endPair (φ ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩)).2 := by
      simp only [g, hnotlt, hgt', ↓reduceDIte]
      have hsub : (⟨τ (τ c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hτ_inv (τ c)] using hgt'⟩⟩ : A) =
          ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩ := Subtype.ext (hτ_inv c)
      rw [hsub]
    have hadj_c : Gᶜ.Adj u v := by
      rw [hu_eq, hv_eq, hu1, hv2]
      exact hend_adj _
    exact hadj_c.2 huv
  · have huv_eq : u = v := by rw [hu_eq, hv_eq, ← heq]
    exact G.ne_of_adj huv huv_eq
  · have hnotlt : ¬ (c < τ c) := lt_asymm hgt
    have hlt' : τ c < τ (τ c) := by
      rw [hτ_inv c]
      exact hgt
    have hu2 : g c = (endPair (φ ⟨τ c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩⟩)).2 := by
      simp [g, hnotlt, hgt]
    have hv1 : g (τ c) = (endPair (φ ⟨τ c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩⟩)).1 := by
      simp [g, hlt']
    have hadj_c : Gᶜ.Adj v u := by
      rw [hu_eq, hv_eq, hu2, hv1]
      exact hend_adj _
    exact hadj_c.2 huv.symm

end LinearDP.BarriersAndInvolution
