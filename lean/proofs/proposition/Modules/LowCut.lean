import WeightedCut
import HighSums
import Three.DimensionThree
open Matrix Finset ThreeAudit
open MomentAudit (negTwice)
open scoped ComplexOrder
noncomputable section
namespace C862

theorem coordinates_cut {x y z : ℝ} (hu : x^2+y^2+z^2=1) (hs : x+y+z=0)
    (h1 : y ≤ x) (h2 : z ≤ y) (C : Mat) (hc : Cᴴ=C) (ht : trace (jump (diag3 x y z) C)=0)
    (l : ℝ) (pick : PhaseCase x y z C l) :
    enough (1+dot C C) (moment (jump (diag3 x y z) C)) l := by
  rcases pick with ⟨o,v,test⟩|⟨ey,v,test⟩
  · exact principal_case hu hs h1 h2 C hc ht o v test
  subst y
  have ez : z = -x := by linarith
  subst z
  exact singular_case (by nlinarith only [hu]) C hc ht v test

theorem three_cut (L : Mat) (ht : trace L=0) (hn : L≠0)
    (l : ℝ) (h : ((l:ℂ) • (1 : Channel) - negTwice L).PosSemidef) :
    Cut (2*(↑(3:ℕ):ℝ)-2) (2*(↑(3:ℕ):ℝ)*Residual.hs L)
      (Residual.moments (2*(↑(3:ℕ):ℝ)) L) l := by
  have H := CB5D.negTwice_isHermitian L
  let V : Channel := H.eigenvectorUnitary
  let f := H.eigenvalues
  have hv : Vᴴ*V=1 := Unitary.coe_star_mul_self H.eigenvectorUnitary
  have d : negTwice L = V * specDiag f * Vᴴ := H.spectral_theorem
  obtain ⟨t0,e0⟩ := HighAudit.actual_moments L ht V f hv d
  obtain ⟨w,U,x,y,z,C,hw,u,v,hc,_,hs,hu,a,b,j,r⟩ := choose_phase L ht hn
  have bnd := transport_bound L U u v l w h
  obtain ⟨Y,hY,q⟩ := scaled_spectrum L U u v w V f hv d
  rw [← j] at bnd q
  have tr : trace (jump (diag3 x y z) C)=0 := by
    rw [j,basis_trace u,trace_smul,ht,smul_zero]
  obtain ⟨t,e⟩ := ThreeAudit.actual_moments hu C hc tr Y _ hY q
  rw [← Finset.mul_sum,t0] at t
  simp only [mul_pow,← Finset.mul_sum,e0] at e
  have c := coordinates_cut hu hs a b C hc tr _ (apply_plane concrete_plane hc hs hu r bnd)
  have pos := sq_pos_of_pos (Complex.normSq_pos.mpr hw)
  unfold Cut
  norm_num at t e ⊢
  rcases c with c|⟨_,c⟩
  · left
    apply le_of_mul_le_mul_left _ pos
    linarith only [c,e,congrArg (fun a : ℝ => a^2) t]
  right
  apply le_of_mul_le_mul_left _ pos
  rw [← t,← e] at c
  linarith only [c]

end C862
#print axioms C862.three_cut
