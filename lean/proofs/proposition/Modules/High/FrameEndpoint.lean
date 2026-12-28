import High.Outer
open Matrix Finset
noncomputable section
namespace Residual
variable {n ι κ α : Type} [Fintype n] [Fintype ι] [Fintype κ] [Fintype α]
theorem energy_cap (A : M n) : energy A ≤ (hs A)^2 := by
  have h := two_swaps A A
  rw [pair_diag,Complex.normSq_ofReal] at h
  have eq : hs (A*Aᴴ) = energy A := by
    unfold hs energy
    rw [conjTranspose_mul,conjTranspose_conjTranspose, Matrix.mul_assoc A Aᴴ (A*Aᴴ),
      trace_mul_comm A]
    simp only [Matrix.mul_assoc]
  have e : hs (Aᴴ*A) = energy A := by
    unfold hs energy
    rw [conjTranspose_mul,conjTranspose_conjTranspose]
  linarith only [h,e,eq]

theorem energy_top (A : M n) {p : ℝ}
    (top : ∀ x : n → ℂ, ∑ i, ‖(Aᴴ *ᵥ x) i‖^2 ≤ p*(∑ i, ‖x i‖^2)) :
    energy A ≤ p*hs A := by
  have h : hs (Aᴴ*A) = energy A := by
    unfold hs energy; rw [conjTranspose_mul,conjTranspose_conjTranspose]
  rw [← h,hs_sum,hs_sum,sum_comm,sum_comm (s:=univ) (t:=univ)
    (f:=fun i j => ‖A i j‖^2),Finset.mul_sum]
  exact sum_le_sum fun j _ => top (fun i => A i j)

end Residual
