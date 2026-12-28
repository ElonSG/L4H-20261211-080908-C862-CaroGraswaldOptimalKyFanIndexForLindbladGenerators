import AlignedEndpoint
import AlignedFrame
open Matrix Residual Finset CB5D
open MomentAudit (negTwice)
open scoped ComplexOrder
noncomputable section
namespace HighAudit
variable {d m : ℕ}
theorem actual_moments (L : SmallMatrix d) (h : trace L=0)
    (V : Channel d) (f : Index d → ℝ) (v : Vᴴ*V=1)
    (e : negTwice L=V * diagonal (fun i => (f i : ℂ)) * Vᴴ) :
    ∑ i, f i = 2*(d:ℝ)*hs L ∧ ∑ i, f i^2 = moments (2*d) L := by
  obtain ⟨t,q⟩ := spectral_trace_moments v e
  have p : trace (Lᴴ*L) = (hs L:ℂ) := pair_diag L
  rw [MomentAudit.first _ h,Fintype.card_fin,p] at t
  rw [MomentAudit.second _ h,Fintype.card_fin,p] at q
  constructor
  · exact_mod_cast t.symm
  have r := congrArg Complex.re q.symm
  norm_num [Complex.mul_re,Complex.mul_im,← Complex.ofReal_pow,Complex.normSq_eq_norm_sq] at r
  exact r

end HighAudit
