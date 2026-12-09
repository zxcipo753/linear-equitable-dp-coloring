module

public import LinearDP.GeneralDP.CliqueSums

@[expose] public section

/-!
# General DP-Coloring Engine (Theorem 1 Upper Bounds)

Assembles Sections 3–5 (`Params`, `BoardPrep`, `Switches`, `CliqueSums`) together with
the auxiliary padding reductions from `AuxReductionsContract` to export
`general_dp_theorem1 : LinearDP.Contracts.Theorem1UpperFinNatStmt`.
-/

namespace LinearDP.GeneralDP

open LinearDP.SpecGate LinearDP.Contracts

/-- The empty graph on `Fin 0` is trivially SEDP `k`-colorable. -/
lemma sedp_zero (k : ℕ) (G : SimpleGraph (Fin 0)) : SEDPColorable G k := by
  intro H
  refine ⟨Fin.elim0, ⟨⟨fun v => v.elim0, fun u => u.elim0⟩, ?_⟩, ?_⟩
  · intro c
    have hcard : (KCover.colorClass (Fin.elim0 : Fin 0 → ℕ) c).card = 0 := by
      simp [KCover.colorClass]
    rw [hcard]
    exact Nat.zero_le _
  · have hcard : (KCover.fullColors k (Fin.elim0 : Fin 0 → ℕ)).card = 0 := by
      simp [KCover.fullColors]
    rw [hcard]
    exact Nat.zero_le _

/-- Transport `core_sedp_theorem` across parameter equalities. -/
lemma sedp_of_coreParams (P : CoreParams) (hload : P.LoadOk)
    (hQR : QuotaRadoContract) (hCE : ClusterExpansionContract)
    {n k Δ : ℕ} (hn : P.n = n) (hk : P.k = k) (hΔ : P.Δ = Δ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hdeg : G.maxDegree ≤ Δ) :
    SEDPColorable G k := by
  subst hn; subst hk; subst hΔ
  exact fun H => core_sedp_theorem P hload hdeg H hQR hCE

/-- Core `(Fin n, ℕ)` upper bounds of Theorem 1
(`100Δ` EDP, `332Δ` SEDP, and `200Δ` SEDP whenever `2 * k * cap n k ≤ 3 * n`). -/
theorem general_dp_theorem1
    (hQR : LinearDP.Contracts.QuotaRadoContract)
    (hCE : LinearDP.Contracts.ClusterExpansionContract)
    (hAux : LinearDP.Contracts.AuxReductionsContract) :
    LinearDP.Contracts.Theorem1UpperFinNatStmt := by
  rcases hAux with ⟨_, _, hPadSmall, hPadMult⟩
  refine ⟨?_, ?_, ?_⟩
  · -- (1) 100Δ EDP via padding n to N = cap n k * k (R = 1, x ≥ 100)
    intro Δ k hΔ hk n G _ hdeg
    by_cases hn0 : n = 0
    · subst hn0
      exact (sedp_zero k G).toEDP
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      have hk1 : 1 ≤ k := by omega
      have hm_pos : 1 ≤ cap n k := cap_pos hn_pos hk1
      refine hPadMult Δ n k hk1 ?_ G hdeg
      intro G' _ hdeg'
      obtain ⟨P, hPn, hPk, hPΔ, hload⟩ := coreParams_row100 hΔ hk hm_pos
      exact sedp_of_coreParams P hload hQR hCE hPn hPk hPΔ G' hdeg'
  · -- (2) 332Δ SEDP (padding 1 ≤ n < k to Fin k; direct row 332 for n ≥ k)
    intro Δ k hΔ hk n G _ hdeg
    by_cases hn0 : n = 0
    · subst hn0
      exact sedp_zero k G
    · by_cases hkn : k ≤ n
      · obtain ⟨P, hPn, hPk, hPΔ, hload⟩ := coreParams_row332 hΔ hk hkn
        exact sedp_of_coreParams P hload hQR hCE hPn hPk hPΔ G hdeg
      · refine hPadSmall Δ n k (by omega) (by omega) ?_ G hdeg
        intro G' _ hdeg'
        obtain ⟨P, hPn, hPk, hPΔ, hload⟩ :=
          coreParams_row100 hΔ (by omega : 100 * Δ ≤ k) (le_refl 1)
        exact sedp_of_coreParams P hload hQR hCE (by simpa using hPn) hPk hPΔ G' hdeg'
  · -- (3) 200Δ SEDP when 2 * k * cap n k ≤ 3 * n (padding 1 ≤ n < k to Fin k; row 200 for n ≥ k)
    intro Δ k hΔ hk n G _ hdeg hratio
    by_cases hn0 : n = 0
    · subst hn0
      exact sedp_zero k G
    · by_cases hkn : k ≤ n
      · obtain ⟨P, hPn, hPk, hPΔ, hload⟩ := coreParams_row200 hΔ hk hkn hratio
        exact sedp_of_coreParams P hload hQR hCE hPn hPk hPΔ G hdeg
      · refine hPadSmall Δ n k (by omega) (by omega) ?_ G hdeg
        intro G' _ hdeg'
        obtain ⟨P, hPn, hPk, hPΔ, hload⟩ :=
          coreParams_row100 hΔ (by omega : 100 * Δ ≤ k) (le_refl 1)
        exact sedp_of_coreParams P hload hQR hCE (by simpa using hPn) hPk hPΔ G' hdeg'

end LinearDP.GeneralDP
