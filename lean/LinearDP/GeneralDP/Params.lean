module

public import LinearDP.SpecGate
public import LinearDP.Contracts
public import Mathlib.Tactic

@[expose] public section

/-!
# Parameters and Rational Scaling Table for General DP-Coloring (Sections 3 & 5)

Defines `CoreParams` for the general regime `n ≥ k ≥ 1`, `Δ ≥ 1`, `100 * m * Δ ≤ n`,
proves all exact integer/rational rounding identities for `A`, `T`, `L`, and verifies
the three rows of the rational load table `(100Δ, 200Δ, 332Δ)`.
-/

namespace LinearDP.GeneralDP

open LinearDP.SpecGate

/-- Basic parameter package for the core general DP-coloring regime (`n ≥ k ≥ 1`, `Δ ≥ 1`,
`100 * d ≤ n` where `d = ⌈n/k⌉ * Δ`). -/
structure CoreParams where
  n : ℕ
  k : ℕ
  Δ : ℕ
  hΔ : 1 ≤ Δ
  hk : 1 ≤ k
  hkn : k ≤ n
  h100 : 100 * (cap n k * Δ) ≤ n

namespace CoreParams

def m (P : CoreParams) : ℕ := cap P.n P.k
def N (P : CoreParams) : ℕ := P.m * P.k
def r (P : CoreParams) : ℕ := rem P.n P.k
def s (P : CoreParams) : ℕ := P.k - P.r
def d (P : CoreParams) : ℕ := P.m * P.Δ
def A (P : CoreParams) : ℚ := ((P.n : ℚ) - (P.d : ℚ)) / 4
def T (P : CoreParams) : ℕ := (P.n - P.d + 1) / 2
def L (P : CoreParams) : ℚ := ((P.n : ℚ) - 5 * (P.d : ℚ)) / 4
def U_R (P : CoreParams) : ℚ := (P.N : ℚ) * (P.d : ℚ) / P.L ^ 2
def U_S (P : CoreParams) : ℚ := P.A * (P.d : ℚ) / P.L ^ 2

/-- Cluster-expansion load condition `(1 + (7/2) U_R)^2 (1 + (7/2) U_S)^2 ≤ 7/2`. -/
def LoadOk (P : CoreParams) : Prop :=
  (1 + (7 / 2 : ℚ) * P.U_R) ^ 2 * (1 + (7 / 2 : ℚ) * P.U_S) ^ 2 ≤ (7 / 2 : ℚ)

lemma hn_pos (P : CoreParams) : 0 < P.n := lt_of_lt_of_le P.hk P.hkn

lemma hm_pos (P : CoreParams) : 1 ≤ P.m := cap_pos P.hn_pos P.hk

lemma hr_pos (P : CoreParams) : 1 ≤ P.r := rem_pos P.hn_pos P.hk

lemma hr_le (P : CoreParams) : P.r ≤ P.k := rem_le P.hn_pos P.hk

lemma hd_pos (P : CoreParams) : 1 ≤ P.d := by
  have hm := P.hm_pos
  have hΔ := P.hΔ
  change 1 ≤ P.m * P.Δ
  nlinarith

lemma hd_le (P : CoreParams) : 100 * P.d ≤ P.n := P.h100

lemma hn_eq (P : CoreParams) : (P.m - 1) * P.k + P.r = P.n :=
  mul_cap_add_rem P.hn_pos P.hk

lemma hN_eq (P : CoreParams) : P.N = P.n + P.s := by
  have h1 : (P.m - 1) * P.k + P.k = P.m * P.k := by
    rw [← Nat.succ_mul]
    congr 1
    have := P.hm_pos
    omega
  have h2 := P.hn_eq
  have h3 := P.hr_le
  change P.m * P.k = P.n + (P.k - P.r)
  omega

lemma hA_eq_L_add_d (P : CoreParams) : P.A = P.L + (P.d : ℚ) := by
  unfold A L
  ring

lemma hL_pos (P : CoreParams) : 0 < P.L := by
  unfold L
  have hd : (1 : ℚ) ≤ (P.d : ℚ) := by exact_mod_cast P.hd_pos
  have h100 : (100 : ℚ) * (P.d : ℚ) ≤ (P.n : ℚ) := by exact_mod_cast P.hd_le
  linarith

lemma hA_pos (P : CoreParams) : 0 < P.A := by
  have hL := P.hL_pos
  have hd : (0 : ℚ) ≤ (P.d : ℚ) := Nat.cast_nonneg _
  linarith [P.hA_eq_L_add_d]

lemma hL_le_A (P : CoreParams) : P.L ≤ P.A := by
  have hd : (0 : ℚ) ≤ (P.d : ℚ) := Nat.cast_nonneg _
  linarith [P.hA_eq_L_add_d]

lemma hT_pos (P : CoreParams) : 1 ≤ P.T := by
  have hd := P.hd_pos
  have h100 := P.hd_le
  unfold T
  omega

lemma hT_lt_n (P : CoreParams) : P.T < P.n := by
  have hd := P.hd_pos
  have h100 := P.hd_le
  unfold T
  omega

lemma hT_add_floor (P : CoreParams) : P.T + (P.n - P.d) / 2 = P.n - P.d := by
  unfold T
  omega

lemma hT_sub_half_ge (P : CoreParams) : P.n - P.d ≤ 4 * (P.T - P.T / 2) := by
  unfold T
  omega

lemma hT_sub_half_ge_d (P : CoreParams) : P.d ≤ P.T - P.T / 2 := by
  have h1 := P.hT_sub_half_ge
  have h100 := P.hd_le
  omega

lemma hT_sub_half_rat (P : CoreParams) : P.L ≤ ((P.T - P.T / 2 - P.d : ℕ) : ℚ) := by
  have hge := P.hT_sub_half_ge
  have hged := P.hT_sub_half_ge_d
  have h100 := P.hd_le
  have hsub1 : (P.n - P.d : ℕ) + P.d = P.n := by omega
  have hsub2 : (P.T - P.T / 2 - P.d : ℕ) + P.d = P.T - P.T / 2 := by omega
  have hge_q : ((P.n - P.d : ℕ) : ℚ) ≤ 4 * ((P.T - P.T / 2 : ℕ) : ℚ) := by exact_mod_cast hge
  have h1_q : ((P.n - P.d : ℕ) : ℚ) + (P.d : ℚ) = (P.n : ℚ) := by exact_mod_cast hsub1
  have h2_q : ((P.T - P.T / 2 - P.d : ℕ) : ℚ) + (P.d : ℚ) = ((P.T - P.T / 2 : ℕ) : ℚ) := by
    exact_mod_cast hsub2
  unfold L
  linarith

lemma hCaseH_h_gt_Ad (P : CoreParams) {t : ℕ} (ht : t < P.T) :
    P.A + (P.d : ℚ) < ((P.n - t : ℕ) : ℚ) := by
  have h100 := P.hd_le
  have hd := P.hd_pos
  have h2t : 2 * t < P.n - P.d := by
    unfold T at ht
    omega
  have htn : t ≤ P.n := by omega
  have hsub : (P.n - t : ℕ) + t = P.n := by omega
  have hsub_q : ((P.n - t : ℕ) : ℚ) + (t : ℚ) = (P.n : ℚ) := by exact_mod_cast hsub
  have h2t_q : 2 * (t : ℚ) < (P.n : ℚ) - (P.d : ℚ) := by
    have : 2 * t + P.d < P.n := by omega
    have hq : 2 * (t : ℚ) + (P.d : ℚ) < (P.n : ℚ) := by exact_mod_cast this
    linarith
  have hd_q : (1 : ℚ) ≤ (P.d : ℚ) := by exact_mod_cast hd
  have h100_q : (100 : ℚ) * (P.d : ℚ) ≤ (P.n : ℚ) := by exact_mod_cast h100
  unfold A
  linarith

lemma hCaseH_d_lt_A1 (P : CoreParams) : (P.d : ℚ) < P.A + 1 := by
  have hL := P.hL_pos
  linarith [P.hA_eq_L_add_d]

lemma hCaseH_d_lt_h (P : CoreParams) {t : ℕ} (ht : t < P.T) : P.d < P.n - t := by
  have h100 := P.hd_le
  have hd := P.hd_pos
  unfold T at ht
  omega

lemma hCaseU_b_le (P : CoreParams) {b : ℕ} (hb : (b : ℚ) < 2 * P.A) :
    b ≤ (P.n - P.d) / 2 := by
  have h100 := P.hd_le
  unfold A at hb
  have hlt : (2 * b : ℚ) < (P.n : ℚ) - (P.d : ℚ) := by linarith
  have hlt' : (2 * b + P.d : ℚ) < (P.n : ℚ) := by linarith
  have hnat : 2 * b + P.d < P.n := by exact_mod_cast hlt'
  omega

lemma hUR_nonneg (P : CoreParams) : 0 ≤ P.U_R := by
  unfold U_R
  positivity

lemma hUS_nonneg (P : CoreParams) : 0 ≤ P.U_S := by
  unfold U_S
  have hA := P.hA_pos
  positivity

/-! ## Rational Scaling Identities (Eq. (10)) and Table Rows -/

lemma UR_eq_scale (P : CoreParams) :
    P.U_R =
      16 * ((P.N : ℚ) / (P.n : ℚ)) * ((P.n : ℚ) / (P.d : ℚ)) /
        (((P.n : ℚ) / (P.d : ℚ)) - 5) ^ 2 := by
  have hn : (P.n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt P.hn_pos)
  have hd : (P.d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt P.hd_pos)
  have hL : P.L ≠ 0 := ne_of_gt P.hL_pos
  have hLpos : 0 < P.L := P.hL_pos
  have hdpos : (0 : ℚ) < (P.d : ℚ) := Nat.cast_pos.mpr P.hd_pos
  have hx5 : (P.n : ℚ) / (P.d : ℚ) - 5 ≠ 0 := by
    have : (P.n : ℚ) / (P.d : ℚ) - 5 = 4 * P.L / (P.d : ℚ) := by
      unfold L
      field_simp [hd]
    rw [this]
    positivity
  unfold U_R L
  field_simp [hn, hd, hx5]
  ring

lemma US_eq_scale (P : CoreParams) :
    P.U_S =
      4 * (((P.n : ℚ) / (P.d : ℚ)) - 1) / (((P.n : ℚ) / (P.d : ℚ)) - 5) ^ 2 := by
  have hd : (P.d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt P.hd_pos)
  have hLpos : 0 < P.L := P.hL_pos
  have hdpos : (0 : ℚ) < (P.d : ℚ) := Nat.cast_pos.mpr P.hd_pos
  have hx5 : (P.n : ℚ) / (P.d : ℚ) - 5 ≠ 0 := by
    have : (P.n : ℚ) / (P.d : ℚ) - 5 = 4 * P.L / (P.d : ℚ) := by
      unfold L
      field_simp [hd]
    rw [this]
    positivity
  unfold U_S A L
  field_simp [hd, hx5]

lemma scale_UR_mono {R₁ R₂ x₁ x₂ : ℚ}
    (hR₁ : 0 ≤ R₁) (hR : R₁ ≤ R₂) (hx₁ : 5 < x₁) (hx : x₁ ≤ x₂) :
    16 * R₁ * x₂ / (x₂ - 5) ^ 2 ≤ 16 * R₂ * x₁ / (x₁ - 5) ^ 2 := by
  have h1 : 0 < x₁ - 5 := by linarith
  have h2 : 0 < x₂ - 5 := by linarith
  have h12 : x₁ - 5 ≤ x₂ - 5 := by linarith
  have hinv1 : (1 : ℚ) / (x₂ - 5) ≤ 1 / (x₁ - 5) := one_div_le_one_div_of_le h1 h12
  have hinv2 : (1 : ℚ) / (x₂ - 5) ^ 2 ≤ 1 / (x₁ - 5) ^ 2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos h1) (pow_le_pow_left₀ (le_of_lt h1) h12 2)
  have hstep1 : x₂ / (x₂ - 5) ^ 2 ≤ x₁ / (x₁ - 5) ^ 2 := by
    have heq2 : x₂ / (x₂ - 5) ^ 2 = 1 / (x₂ - 5) + 5 * (1 / (x₂ - 5) ^ 2) := by
      field_simp [ne_of_gt h2]; ring
    have heq1 : x₁ / (x₁ - 5) ^ 2 = 1 / (x₁ - 5) + 5 * (1 / (x₁ - 5) ^ 2) := by
      field_simp [ne_of_gt h1]; ring
    linarith
  have hpos_lhs : 0 ≤ x₂ / (x₂ - 5) ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
  have hpos_rhs : 0 ≤ x₁ / (x₁ - 5) ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
  have hstep2 : 16 * R₁ * (x₂ / (x₂ - 5) ^ 2) ≤ 16 * R₂ * (x₁ / (x₁ - 5) ^ 2) := by
    nlinarith
  simpa [mul_div_assoc] using hstep2

lemma scale_US_mono {x₁ x₂ : ℚ} (hx₁ : 5 < x₁) (hx : x₁ ≤ x₂) :
    4 * (x₂ - 1) / (x₂ - 5) ^ 2 ≤ 4 * (x₁ - 1) / (x₁ - 5) ^ 2 := by
  have h1 : 0 < x₁ - 5 := by linarith
  have h2 : 0 < x₂ - 5 := by linarith
  have h12 : x₁ - 5 ≤ x₂ - 5 := by linarith
  have hinv1 : (1 : ℚ) / (x₂ - 5) ≤ 1 / (x₁ - 5) := one_div_le_one_div_of_le h1 h12
  have hinv2 : (1 : ℚ) / (x₂ - 5) ^ 2 ≤ 1 / (x₁ - 5) ^ 2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos h1) (pow_le_pow_left₀ (le_of_lt h1) h12 2)
  have heq2 : 4 * (x₂ - 1) / (x₂ - 5) ^ 2 = 4 * (1 / (x₂ - 5)) + 16 * (1 / (x₂ - 5) ^ 2) := by
    field_simp [ne_of_gt h2]; ring
  have heq1 : 4 * (x₁ - 1) / (x₁ - 5) ^ 2 = 4 * (1 / (x₁ - 5)) + 16 * (1 / (x₁ - 5) ^ 2) := by
    field_simp [ne_of_gt h1]; ring
  linarith

lemma loadOk_of_bounds (P : CoreParams) (R₀ x₀ : ℚ)
    (hx₀ : 5 < x₀)
    (hR : (P.N : ℚ) / (P.n : ℚ) ≤ R₀)
    (hx : x₀ ≤ (P.n : ℚ) / (P.d : ℚ))
    (hcheck :
      (1 + (7 / 2 : ℚ) * (16 * R₀ * x₀ / (x₀ - 5) ^ 2)) ^ 2 *
      (1 + (7 / 2 : ℚ) * (4 * (x₀ - 1) / (x₀ - 5) ^ 2)) ^ 2 ≤ (7 / 2 : ℚ)) :
    P.LoadOk := by
  unfold LoadOk
  have hUR_le : P.U_R ≤ 16 * R₀ * x₀ / (x₀ - 5) ^ 2 := by
    rw [P.UR_eq_scale]
    exact scale_UR_mono (by positivity) hR hx₀ hx
  have hUS_le : P.U_S ≤ 4 * (x₀ - 1) / (x₀ - 5) ^ 2 := by
    rw [P.US_eq_scale]
    exact scale_US_mono hx₀ hx
  have h1 : 0 ≤ 1 + (7 / 2 : ℚ) * P.U_R := by linarith [P.hUR_nonneg]
  have h2 : 0 ≤ 1 + (7 / 2 : ℚ) * P.U_S := by linarith [P.hUS_nonneg]
  have h1' : 1 + (7 / 2 : ℚ) * P.U_R ≤ 1 + (7 / 2 : ℚ) * (16 * R₀ * x₀ / (x₀ - 5) ^ 2) := by
    linarith
  have h2' : 1 + (7 / 2 : ℚ) * P.U_S ≤ 1 + (7 / 2 : ℚ) * (4 * (x₀ - 1) / (x₀ - 5) ^ 2) := by
    linarith
  have hsq1 :
      (1 + (7 / 2 : ℚ) * P.U_R) ^ 2 ≤
        (1 + (7 / 2 : ℚ) * (16 * R₀ * x₀ / (x₀ - 5) ^ 2)) ^ 2 :=
    pow_le_pow_left₀ h1 h1' 2
  have hsq2 :
      (1 + (7 / 2 : ℚ) * P.U_S) ^ 2 ≤
        (1 + (7 / 2 : ℚ) * (4 * (x₀ - 1) / (x₀ - 5) ^ 2)) ^ 2 :=
    pow_le_pow_left₀ h2 h2' 2
  exact (mul_le_mul hsq1 hsq2 (sq_nonneg _) (sq_nonneg _)).trans hcheck

end CoreParams

lemma cap_mul_self {m k : ℕ} (hk : 1 ≤ k) : cap (m * k) k = m := by
  unfold cap
  have h1 : m * k + k - 1 = k * m + (k - 1) := by
    rw [Nat.mul_comm]
    omega
  rw [h1, Nat.mul_add_div (by omega : 0 < k)]
  have h2 : (k - 1) / k = 0 := Nat.div_eq_of_lt (by omega)
  omega

/-- Row 1 of the rational table: `n = m * k`, `k ≥ 100Δ` (`R = 1`, `x ≥ 100`). -/
lemma coreParams_row100 {Δ k m : ℕ} (hΔ : 1 ≤ Δ) (hk : 100 * Δ ≤ k) (hm : 1 ≤ m) :
    ∃ P : CoreParams, P.n = m * k ∧ P.k = k ∧ P.Δ = Δ ∧ P.LoadOk := by
  have hk1 : 1 ≤ k := by omega
  have hcap : cap (m * k) k = m := cap_mul_self hk1
  have hkn : k ≤ m * k := Nat.le_mul_of_pos_left k hm
  have h100 : 100 * (cap (m * k) k * Δ) ≤ m * k := by
    rw [hcap]
    nlinarith
  let P : CoreParams := ⟨m * k, k, Δ, hΔ, hk1, hkn, h100⟩
  refine ⟨P, rfl, rfl, rfl, ?_⟩
  apply P.loadOk_of_bounds 1 100 (by norm_num)
  · have hN : P.N = P.n := by
      change cap (m * k) k * k = m * k
      rw [hcap]
    have hn : (P.n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt P.hn_pos)
    rw [hN, div_self hn]
  · have hd_pos : (0 : ℚ) < (P.d : ℚ) := Nat.cast_pos.mpr P.hd_pos
    rw [le_div_iff₀ hd_pos]
    have : (100 : ℚ) * (P.d : ℚ) ≤ (P.n : ℚ) := by exact_mod_cast P.hd_le
    linarith
  · norm_num

/-- Row 2 of the rational table: `k ≥ 200Δ`, `k ≤ n`, `2 * k * cap n k ≤ 3 * n`
(`R ≤ 3/2`, `x ≥ 400/3`). -/
lemma coreParams_row200 {Δ k n : ℕ} (hΔ : 1 ≤ Δ) (hk : 200 * Δ ≤ k) (hkn : k ≤ n)
    (hratio : 2 * k * cap n k ≤ 3 * n) :
    ∃ P : CoreParams, P.n = n ∧ P.k = k ∧ P.Δ = Δ ∧ P.LoadOk := by
  have hk1 : 1 ≤ k := by omega
  have h100 : 100 * (cap n k * Δ) ≤ n := by nlinarith
  let P : CoreParams := ⟨n, k, Δ, hΔ, hk1, hkn, h100⟩
  refine ⟨P, rfl, rfl, rfl, ?_⟩
  apply P.loadOk_of_bounds (3 / 2) (400 / 3) (by norm_num)
  · have hn_pos : (0 : ℚ) < (P.n : ℚ) := Nat.cast_pos.mpr P.hn_pos
    rw [div_le_iff₀ hn_pos]
    have hr : (2 : ℚ) * (P.N : ℚ) ≤ (3 : ℚ) * (P.n : ℚ) := by
      have : 2 * (cap n k * k) ≤ 3 * n := by nlinarith
      exact_mod_cast this
    linarith
  · have hd_pos : (0 : ℚ) < (P.d : ℚ) := Nat.cast_pos.mpr P.hd_pos
    rw [le_div_iff₀ hd_pos]
    have h3 : 400 * (cap n k * Δ) ≤ 3 * n := by nlinarith
    have h3q : (400 : ℚ) * (P.d : ℚ) ≤ (3 : ℚ) * (P.n : ℚ) := by exact_mod_cast h3
    linarith
  · norm_num

/-- Row 3 of the rational table: `k ≥ 332Δ`, `k ≤ n` (`R ≤ 2`, `x ≥ 166`). -/
lemma coreParams_row332 {Δ k n : ℕ} (hΔ : 1 ≤ Δ) (hk : 332 * Δ ≤ k) (hkn : k ≤ n) :
    ∃ P : CoreParams, P.n = n ∧ P.k = k ∧ P.Δ = Δ ∧ P.LoadOk := by
  have hk1 : 1 ≤ k := by omega
  have hn_pos : 0 < n := lt_of_lt_of_le hk1 hkn
  have hN_lt : cap n k * k < 2 * n := by
    have hlt := pred_cap_mul_lt hn_pos hk1
    have hm1 := cap_pos hn_pos hk1
    have hsub : (cap n k - 1) * k + k = cap n k * k := by
      rw [← Nat.succ_mul]
      congr 1
      omega
    omega
  have h166 : 166 * (cap n k * Δ) ≤ n := by nlinarith
  have h100 : 100 * (cap n k * Δ) ≤ n := by nlinarith
  let P : CoreParams := ⟨n, k, Δ, hΔ, hk1, hkn, h100⟩
  refine ⟨P, rfl, rfl, rfl, ?_⟩
  apply P.loadOk_of_bounds 2 166 (by norm_num)
  · have hn_q : (0 : ℚ) < (P.n : ℚ) := Nat.cast_pos.mpr P.hn_pos
    rw [div_le_iff₀ hn_q]
    have hNq : (P.N : ℚ) < 2 * (P.n : ℚ) := by exact_mod_cast hN_lt
    linarith
  · have hd_pos : (0 : ℚ) < (P.d : ℚ) := Nat.cast_pos.mpr P.hd_pos
    rw [le_div_iff₀ hd_pos]
    have h166q : (166 : ℚ) * (P.d : ℚ) ≤ (P.n : ℚ) := by exact_mod_cast h166
    linarith
  · norm_num

end LinearDP.GeneralDP
