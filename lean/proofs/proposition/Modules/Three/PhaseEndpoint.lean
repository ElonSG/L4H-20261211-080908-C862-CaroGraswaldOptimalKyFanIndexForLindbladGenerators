import Three.SpectrumBridge
open Matrix MomentAudit Finset
open scoped ComplexOrder ComplexConjugate
noncomputable section
namespace ThreeAudit

def PlaneEstimate : Prop :=
  ∀ (x y z : ℝ) (C : Mat), Cᴴ=C → ∀ l : ℝ,
    ((l:ℂ) • (1:Channel) - negTwice (jump (diag3 x y z) C)).PosSemidef →
    plane ((x-z)^2/2+((C 0 0).re-(C 2 2).re)^2/2+edge C 0 2)
      (2*(x-z)^2*edge C 0 2) ≤ l

theorem apply_plane (p : PlaneEstimate) {x y z l : ℝ} {C : Mat}
    (hc : Cᴴ=C) (hs : x+y+z=0) (hu : x^2+y^2+z^2=1) (r : Branch x y z C)
    (b : ((l:ℂ) • (1:Channel) - negTwice (jump (diag3 x y z) C)).PosSemidef) :
    PhaseCase x y z C l := by
  have pl := p x y z C hc l b
  rcases r with ⟨o,v⟩|⟨ey,v⟩
  · refine .inl ⟨o,v,le_trans (compression_monotone ?_ ?_) pl⟩
    · exact add_nonneg (by positivity) (edge_nonneg ..)
    · linarith only [sq_nonneg ((C 0 0).re-(C 2 2).re)]
  refine .inr ⟨ey,v,?_⟩
  have ez : z = -x := by linarith
  have h : x^2=1/2 := by rw [ey,ez] at hu; linarith only [hu]
  have a : (x-z)^2 = 2 := by rw [ez]; linarith only [h]
  have t : dot (diag3 x y z) C ^ 2 = ((C 0 0).re-(C 2 2).re)^2/2 := by
    rw [diag_dot,ey,ez]
    linear_combination ((C 0 0).re-(C 2 2).re)^2 * h
  rw [t,add_right_comm]
  rw [a] at pl
  norm_num at pl
  exact pl

end ThreeAudit
