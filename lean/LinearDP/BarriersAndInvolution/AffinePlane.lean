module

public import LinearDP.BarriersAndInvolution.C4FreeBarrier
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Prime-Degree Affine Point–Line Graph Barrier (Theorem 3(a2))

For a prime `q ≥ 2`, the bipartite incidence graph between points `(x, y) ∈ (ZMod q)²`
and nonvertical lines `y = u * x + v` (`(u, v) ∈ (ZMod q)²`) has `2 * q²` vertices,
is `q`-regular and `C₄`-free, and realizes the exterior-extension obstruction for all
`1 ≤ k < b (q - b + 1) - \binom{b}{2}` where `b = ⌊q / 2⌋`.
-/

namespace LinearDP.BarriersAndInvolution

open LinearDP.SpecGate

/-- Vertex type of the affine point–line incidence graph over `ZMod q`. -/
abbrev AffineVert (q : ℕ) := (ZMod q × ZMod q) ⊕ (ZMod q × ZMod q)

/-- The bipartite incidence graph between points `(x, y)` and lines `y = u * x + v`
over `ZMod q`. -/
def affineGraph (q : ℕ) : SimpleGraph (AffineVert q) where
  Adj a b :=
    match a, b with
    | Sum.inl (x, y), Sum.inr (u, v) => y = u * x + v
    | Sum.inr (u, v), Sum.inl (x, y) => y = u * x + v
    | _, _ => False
  symm := ⟨by
    rintro (⟨x, y⟩ | ⟨u, v⟩) (⟨x', y'⟩ | ⟨u', v'⟩) h <;> exact h⟩
  loopless := ⟨by
    rintro (⟨x, y⟩ | ⟨u, v⟩) h
    · exact h
    · exact h⟩

instance instDecidableRelAffineGraph (q : ℕ) : DecidableRel (affineGraph q).Adj := by
  intro a b
  cases a with
  | inl p =>
    cases b with
    | inl p' => exact isFalse id
    | inr l =>
      dsimp [affineGraph]
      infer_instance
  | inr l =>
    cases b with
    | inl p =>
      dsimp [affineGraph]
      infer_instance
    | inr l' => exact isFalse id

lemma affineGraph_isRegular {q : ℕ} [NeZero q] :
    (affineGraph q).IsRegularOfDegree q := by
  intro a
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  cases a with
  | inl p =>
    rcases p with ⟨x, y⟩
    symm
    calc q = (Finset.univ : Finset (ZMod q)).card := by simp
      _ = ((affineGraph q).neighborFinset (Sum.inl (x, y))).card := by
        refine Finset.card_bij (fun u _ => Sum.inr (u, y - u * x)) ?_ ?_ ?_
        · intro u _
          rw [SimpleGraph.mem_neighborFinset]
          dsimp [affineGraph]
          ring
        · intro u₁ _ u₂ _ heq
          injection heq with hpair
          exact congrArg Prod.fst hpair
        · intro b hb
          rw [SimpleGraph.mem_neighborFinset] at hb
          cases b with
          | inl _ => exact False.elim hb
          | inr l =>
            rcases l with ⟨u, v⟩
            dsimp [affineGraph] at hb
            refine ⟨u, Finset.mem_univ _, ?_⟩
            congr 1
            ext
            · rfl
            · rw [hb]
              ring
  | inr l =>
    rcases l with ⟨u, v⟩
    symm
    calc q = (Finset.univ : Finset (ZMod q)).card := by simp
      _ = ((affineGraph q).neighborFinset (Sum.inr (u, v))).card := by
        refine Finset.card_bij (fun x _ => Sum.inl (x, u * x + v)) ?_ ?_ ?_
        · intro x _
          rw [SimpleGraph.mem_neighborFinset]
          rfl
        · intro x₁ _ x₂ _ heq
          injection heq with hpair
          exact congrArg Prod.fst hpair
        · intro b hb
          rw [SimpleGraph.mem_neighborFinset] at hb
          cases b with
          | inl p =>
            rcases p with ⟨x, y⟩
            dsimp [affineGraph] at hb
            refine ⟨x, Finset.mem_univ _, ?_⟩
            congr 1
            ext
            · rfl
            · exact hb.symm
          | inr _ => exact False.elim hb

private lemma zmod_mul_eq_zero {q : ℕ} (hq : Nat.Prime q) {a b : ZMod q}
    (h : a * b = 0) : a = 0 ∨ b = 0 := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have hcast : ((a.val * b.val : ℕ) : ZMod q) = 0 := by
    push_cast
    simpa [ZMod.natCast_zmod_val] using h
  have hdvd : q ∣ a.val * b.val := (ZMod.natCast_eq_zero_iff _ _).mp hcast
  rcases hq.dvd_mul.mp hdvd with ha | hb
  · left
    have h0 : ((a.val : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr ha
    simpa [ZMod.natCast_zmod_val] using h0
  · right
    have h0 : ((b.val : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hb
    simpa [ZMod.natCast_zmod_val] using h0

lemma affineGraph_isC4Free {q : ℕ} (hq : Nat.Prime q) :
    IsC4Free (affineGraph q) := by
  rw [isC4Free_iff_common_neighbor_unique]
  intro a b hab c d hac hbc had hbd
  cases a with
  | inl pa =>
    rcases pa with ⟨x₁, y₁⟩
    cases b with
    | inl pb =>
      rcases pb with ⟨x₂, y₂⟩
      cases c with
      | inl _ => exact False.elim hac
      | inr lc =>
        rcases lc with ⟨u₁, v₁⟩
        cases d with
        | inl _ => exact False.elim had
        | inr ld =>
          rcases ld with ⟨u₂, v₂⟩
          dsimp [affineGraph] at hac hbc had hbd
          have hx_ne : x₁ - x₂ ≠ 0 := by
            intro hzero
            have hx_eq : x₁ = x₂ := sub_eq_zero.mp hzero
            have hy_eq : y₁ = y₂ := by rw [hac, hbc, hx_eq]
            exact hab (by rw [hx_eq, hy_eq])
          have hmul : (u₁ - u₂) * (x₁ - x₂) = 0 := by
            have h1 : u₁ * (x₁ - x₂) = y₁ - y₂ := by rw [hac, hbc]; ring
            have h2 : u₂ * (x₁ - x₂) = y₁ - y₂ := by rw [had, hbd]; ring
            calc (u₁ - u₂) * (x₁ - x₂) = u₁ * (x₁ - x₂) - u₂ * (x₁ - x₂) := by ring
              _ = (y₁ - y₂) - (y₁ - y₂) := by rw [h1, h2]
              _ = 0 := sub_self _
          have hu_eq : u₁ = u₂ := sub_eq_zero.mp ((zmod_mul_eq_zero hq hmul).resolve_right hx_ne)
          have hv_eq : v₁ = v₂ := by
            have h1 : u₁ * x₁ + v₁ = u₁ * x₁ + v₂ := by rw [← hac, had, hu_eq]
            exact add_left_cancel h1
          rw [hu_eq, hv_eq]
    | inr _ =>
      cases c with
      | inl _ => exact False.elim hac
      | inr _ => exact False.elim hbc
  | inr la =>
    rcases la with ⟨u₁, v₁⟩
    cases b with
    | inl _ =>
      cases c with
      | inl _ => exact False.elim hbc
      | inr _ => exact False.elim hac
    | inr lb =>
      rcases lb with ⟨u₂, v₂⟩
      cases c with
      | inl pc =>
        rcases pc with ⟨x₁, y₁⟩
        cases d with
        | inl pd =>
          rcases pd with ⟨x₂, y₂⟩
          dsimp [affineGraph] at hac hbc had hbd
          have hu_ne : u₁ - u₂ ≠ 0 := by
            intro hzero
            have hu_eq : u₁ = u₂ := sub_eq_zero.mp hzero
            have hv_eq : v₁ = v₂ := by
              have h1 : u₁ * x₁ + v₁ = u₁ * x₁ + v₂ := by rw [← hac, hbc, hu_eq]
              exact add_left_cancel h1
            exact hab (by rw [hu_eq, hv_eq])
          have hmul : (u₁ - u₂) * (x₁ - x₂) = 0 := by
            have h1 : (u₁ - u₂) * x₁ = v₂ - v₁ := by
              have : u₁ * x₁ + v₁ = u₂ * x₁ + v₂ := hac.symm.trans hbc
              calc (u₁ - u₂) * x₁ = (u₁ * x₁ + v₁) - u₂ * x₁ - v₁ := by ring
                _ = (u₂ * x₁ + v₂) - u₂ * x₁ - v₁ := by rw [this]
                _ = v₂ - v₁ := by ring
            have h2 : (u₁ - u₂) * x₂ = v₂ - v₁ := by
              have : u₁ * x₂ + v₁ = u₂ * x₂ + v₂ := had.symm.trans hbd
              calc (u₁ - u₂) * x₂ = (u₁ * x₂ + v₁) - u₂ * x₂ - v₁ := by ring
                _ = (u₂ * x₂ + v₂) - u₂ * x₂ - v₁ := by rw [this]
                _ = v₂ - v₁ := by ring
            calc (u₁ - u₂) * (x₁ - x₂) = (u₁ - u₂) * x₁ - (u₁ - u₂) * x₂ := by ring
              _ = (v₂ - v₁) - (v₂ - v₁) := by rw [h1, h2]
              _ = 0 := sub_self _
          have hx_eq : x₁ = x₂ := sub_eq_zero.mp ((zmod_mul_eq_zero hq hmul).resolve_left hu_ne)
          have hy_eq : y₁ = y₂ := by rw [hac, had, hx_eq]
          rw [hx_eq, hy_eq]
        | inr _ => exact False.elim had
      | inr _ => exact False.elim hac

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.mul_add, ih]
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring

/-- **Theorem 3(a2)**: For every prime `Δ ≥ 2`, the affine point–line graph over `ZMod Δ`
on `2 * Δ²` vertices is `C₄`-free, `Δ`-regular, and realizes the `b = ⌊Δ / 2⌋` obstruction
for all `1 ≤ k` below the quadratic threshold. -/
theorem prime_affine_barrier (Δ : ℕ) (hprime : Nat.Prime Δ) (hΔ2 : 2 ≤ Δ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      IsC4Free G ∧
      G.IsRegularOfDegree Δ ∧
      ∀ k : ℕ, 1 ≤ k →
        (k : ℤ) < ((Δ / 2 : ℕ) : ℤ) * ((Δ : ℤ) - ((Δ / 2 : ℕ) : ℤ) + 1) -
          (((Δ / 2).choose 2 : ℕ) : ℤ) →
        2 * k ≤ n ∧ HasExteriorObstruction G k := by
  classical
  have : NeZero Δ := ⟨hprime.ne_zero⟩
  let n : ℕ := 2 * (Δ * Δ)
  have hcard : Fintype.card (AffineVert Δ) = n := by
    simp [AffineVert, n, two_mul]
  let e : AffineVert Δ ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let G : SimpleGraph (Fin n) := (affineGraph Δ).map e.toEmbedding
  let iso : affineGraph Δ ≃g G := SimpleGraph.Iso.map e (affineGraph Δ)
  have hC4 : IsC4Free G := by
    intro a p hp hlen
    have hp' : (p.map iso.symm.toHom).IsCycle := hp.map iso.symm.injective
    have hlen' : (p.map iso.symm.toHom).length = 4 := by simpa using hlen
    exact affineGraph_isC4Free hprime (p.map iso.symm.toHom) hp' hlen'
  have hreg : G.IsRegularOfDegree Δ := by
    intro w
    have hdeg_eq : G.degree w = (affineGraph Δ).degree (iso.symm w) := by
      simp [SimpleGraph.Iso.degree_eq]
    rw [hdeg_eq]
    exact affineGraph_isRegular (iso.symm w)
  refine ⟨n, G, inferInstance, hC4, hreg, ?_⟩
  intro k hk1 hineq
  let b : ℕ := Δ / 2
  have hb1 : 1 ≤ b := by omega
  have hb_le : b ≤ Δ := by omega
  have h2k : 2 * k ≤ n := by
    have hch_nonneg : (0 : ℤ) ≤ ((b.choose 2 : ℕ) : ℤ) := by omega
    have hk_lt : (k : ℤ) < (b : ℤ) * ((Δ : ℤ) - (b : ℤ) + 1) := by linarith
    have hb_int : (1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb1
    have hb_le_int : (b : ℤ) ≤ (Δ : ℤ) := by exact_mod_cast hb_le
    have hbound : (b : ℤ) * ((Δ : ℤ) - (b : ℤ) + 1) ≤ (Δ : ℤ) * (Δ : ℤ) := by
      nlinarith
    have hk_le_sq : (k : ℤ) ≤ (Δ : ℤ) * (Δ : ℤ) := by linarith
    have hk_le_sq_nat : k ≤ Δ * Δ := by exact_mod_cast hk_le_sq
    dsimp [n]
    omega
  refine ⟨h2k, ?_⟩
  by_cases hbk : b ≤ k
  · exact c4free_exterior_obstruction n G Δ k b hC4 hreg h2k hb1 hbk hineq
  · -- For `1 ≤ k < Δ / 2`, instantiate the `C₄`-free barrier with `b' = k`.
    have hk_lt_b : k < b := Nat.lt_of_not_ge hbk
    have h2choose : 2 * k.choose 2 = k * (k - 1) := two_mul_choose_two k
    have h2choose_z : (2 : ℤ) * ((k.choose 2 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
      have hcast : ((2 * k.choose 2 : ℕ) : ℤ) = ((k * (k - 1) : ℕ) : ℤ) := by
        exact_mod_cast h2choose
      have hsub : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      push_cast at hcast
      rw [hsub] at hcast
      exact hcast
    have hineq_k :
        (k : ℤ) < (k : ℤ) * ((Δ : ℤ) - (k : ℤ) + 1) - ((k.choose 2 : ℕ) : ℤ) := by
      have h3k : 3 * k < 2 * Δ := by omega
      have h3k_z : (3 : ℤ) * (k : ℤ) < (2 : ℤ) * (Δ : ℤ) := by exact_mod_cast h3k
      have hk1_z : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk1
      nlinarith
    exact c4free_exterior_obstruction n G Δ k k hC4 hreg h2k hk1 le_rfl hineq_k

end LinearDP.BarriersAndInvolution
