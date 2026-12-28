import Three.Coordinates
import Mathlib.Algebra.Order.Chebyshev
open Matrix Finset
noncomputable section
namespace ThreeAudit

theorem principal_case {x y z l : ℝ} (hu : x^2+y^2+z^2=1)
    (hs : x+y+z=0) (h1 : y ≤ x) (h2 : z ≤ y)
    (C : Mat) (hc : Cᴴ=C) (ht : trace (jump (diag3 x y z) C) = 0)
    (ho : dot (diag3 x y z) C = 0) (hle : dot C C ≤ 1/2)
    (hl : plane ((x-z)^2/2+edge C 0 2) (2*(x-z)^2*edge C 0 2) ≤ l) :
    enough (1+dot C C) (moment (jump (diag3 x y z) C)) l := by
  obtain ⟨hr,eq⟩ := ordered_gaps hu hs h1 h2
  have hn := offdiag_cost C hc
  have m := jump_excess _ _ (diag_herm x y z) hc ht
  rw [diag_self,hu,ho] at m
  refine principal hr (edge_nonneg C 0 2) (rest_nonneg C) (by linarith) (by linarith) m ?_ hl
  rw [difference_cost,hn,rest]
  have p : 0 ≤ 6-2*(x-z)^2 := by linarith only [eq,sq_nonneg (x-y),sq_nonneg (y-z)]
  have q : 0 ≤ 6-2*(x-z)^2-2*(x-y)^2 := by linarith only [eq,sq_nonneg (y-z)]
  have r : 0 ≤ 6-2*(x-z)^2-2*(y-z)^2 := by linarith only [eq,sq_nonneg (x-y)]
  linarith only [mul_nonneg p (diag_nonneg C),
    mul_nonneg q (edge_nonneg C 0 1),mul_nonneg r (edge_nonneg C 1 2)]

theorem singular_case {x l : ℝ} (hx : x^2=1/2)
    (C : Mat) (hc : Cᴴ=C) (ht : trace (jump (diag3 x 0 (-x)) C)=0)
    (hle : dot C C ≤ 2)
    (hl : plane (1+edge C 0 2+(dot (diag3 x 0 (-x)) C)^2) (4*edge C 0 2) ≤ l) :
    enough (1+dot C C) (moment (jump (diag3 x 0 (-x)) C)) l := by
  have hn := offdiag_cost C hc
  have hu : x^2+(0:ℝ)^2+(-x)^2=1 := by nlinarith
  have hd := diagonal_projection hu C
  have m := jump_excess _ _ (diag_herm x 0 (-x)) hc ht
  rw [diag_self,hu] at m
  have hw : 0 ≤ rest C - (dot (diag3 x 0 (-x)) C)^2 := by
    unfold rest
    linarith only [hd,edge_nonneg C 0 1,edge_nonneg C 1 2]
  refine singular (le_add_of_nonneg_right (sq_nonneg _)) (edge_nonneg C 0 2)
    (by linarith [rest_nonneg C]) hw (by linarith) m ?_ hl
  rw [difference_cost,hn,rest,show (x- -x)^2=2 by nlinarith,
      show (x-0)^2=1/2 by nlinarith,show (0- -x)^2=1/2 by nlinarith]
  linarith only [hd]

end ThreeAudit
