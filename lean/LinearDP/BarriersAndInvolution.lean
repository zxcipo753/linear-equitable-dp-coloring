module

public import LinearDP.SpecGate
public import LinearDP.Contracts
public import LinearDP.BarriersAndInvolution.ExteriorObstruction
public import LinearDP.BarriersAndInvolution.C4FreeBarrier
public import LinearDP.BarriersAndInvolution.AffinePlane
public import LinearDP.BarriersAndInvolution.HighGirthBarrier
public import LinearDP.BarriersAndInvolution.ConstInvolution

@[expose] public section

/-!
# Section 7 Assembly: Quadratic Barriers & Constant-Involution Endpoint (Theorem 3)

Exports `barriers_and_involution_theorem3 : LinearDP.Contracts.Theorem3FinStmt`
combining:
1. `c4free_exterior_obstruction` (Theorem 3(a1))
2. `prime_affine_barrier` (Theorem 3(a2))
3. `high_girth_barrier` (Theorem 3(a3))
4. `const_involution_coloring` (Theorem 3(b))
-/

namespace LinearDP.BarriersAndInvolution

/-- Full `Fin n` proof of Theorem 3 (`LinearDP.Contracts.Theorem3FinStmt`). -/
theorem barriers_and_involution_theorem3 : LinearDP.Contracts.Theorem3FinStmt :=
  ⟨c4free_exterior_obstruction,
   prime_affine_barrier,
   high_girth_barrier,
   const_involution_coloring⟩

end LinearDP.BarriersAndInvolution
