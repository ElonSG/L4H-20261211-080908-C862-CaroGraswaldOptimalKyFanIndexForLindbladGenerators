import Three.PhaseEndpoint
import ThreePlane

open Matrix Finset MomentAudit
open scoped ComplexOrder ComplexConjugate
noncomputable section
namespace ThreeAudit

theorem concrete_plane : PlaneEstimate := by
  intro x y z C hC l hl
  have t : conj (C 0 2) = C 2 0 := congrArg (fun D : Mat => D 2 0) hC
  have e : edge C 0 2 = 2*Complex.normSq (C 0 2) := by
    rw [edge,← t,Complex.normSq_conj,two_mul]
  rw [e]
  exact CB5D.three_plane_bound x y z C hC l hl

end ThreeAudit
