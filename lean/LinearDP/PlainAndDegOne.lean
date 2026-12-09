module

public import LinearDP.SpecGate
public import LinearDP.Contracts
public import LinearDP.PlainAndDegOne.PlainCover
public import LinearDP.PlainAndDegOne.DegOne

@[expose] public section

/-!
# Plain Covers and Maximum Degree One (Theorem 2)

Combines:
1. `LinearDP.PlainAndDegOne.PlainCover.plain_sedp_theorem`: strongly equitable
   coloring for plain `k`-covers when `k ≥ ⌈1 + 256Δ/27⌉` (`Δ ≥ 1`), via
   independent block permutations and conditional cluster expansion.
2. `LinearDP.PlainAndDegOne.DegOne.deg_one_sedp`: strongly equitable coloring
   for arbitrary `k`-covers when `Δ = 1` and `k ≥ 3`, via strong induction on `n`
   and the three-vertex `{u, v, w}` list-compatibility finish.
-/

namespace LinearDP.PlainAndDegOne

/-- Proves `Theorem2FinNatStmt` from
`ClusterExpansionContract` and `AuxReductionsContract`. -/
theorem plain_and_deg_one_theorem2
    (hCE : LinearDP.Contracts.ClusterExpansionContract)
    (hAux : LinearDP.Contracts.AuxReductionsContract) :
    LinearDP.Contracts.Theorem2FinNatStmt :=
  ⟨fun Δ k hΔ hk n G _ hdeg H hplain =>
      PlainCover.plain_sedp_theorem hCE Δ k hΔ hk n G hdeg H hplain,
   fun k hk n G _ hdeg =>
      DegOne.deg_one_sedp hAux k hk n G hdeg⟩

end LinearDP.PlainAndDegOne
