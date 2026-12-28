import ReorderAxes
open Matrix Residual Finset
noncomputable section
namespace HighAudit
variable {d m : ℕ} {U V : Axes d m}

theorem recover (ur : U*Uᴴ=1) (vr : V*Vᴴ=1) (L : Square (Fin d)) :
    frame U V (Uᴴ*L*V) = L := by
  unfold frame
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,ur,Matrix.one_mul,Matrix.mul_assoc,vr,Matrix.mul_one]

end HighAudit
