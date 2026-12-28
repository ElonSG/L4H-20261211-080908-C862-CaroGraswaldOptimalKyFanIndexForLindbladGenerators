import LowCut
import HighCut

open Matrix Finset CB5D Residual
open MomentAudit (negTwice)
open scoped ComplexOrder
noncomputable section
namespace C862

private theorem dimension_two_moment (L : SmallMatrix 2) (hL : L.trace = 0) :
    (negTwice L * negTwice L).trace = 8 * ((Lᴴ * L).trace)^2 := by
  let Q := Lᴴ * L
  have hdet : Q.det = star L.det * L.det := by
    rw [Matrix.det_mul, Matrix.det_conjTranspose]
  have hq := two_trace_square Q
  have hl := two_traceless_trace_square L hL
  have hnorm : (Complex.normSq ((L * L).trace) : ℂ) = 4 * Q.det := by
    rw [← Complex.mul_conj, hl, hdet, map_mul]
    simp only [map_neg, map_ofNat, Complex.star_def]
    ring
  rw [MomentAudit.second L hL]
  change 2 * (Fintype.card (Fin 2) : ℂ) * (Q * Q).trace +
    4 * Q.trace ^ 2 + 2 * (Complex.normSq ((L * L).trace) : ℂ) = 8 * Q.trace ^ 2
  rw [Fintype.card_fin, hnorm]
  linear_combination 4 * hq

theorem two_cut (L : SmallMatrix 2) (ht : trace L=0) (l : ℝ) :
    Cut (2*(↑(2:ℕ):ℝ)-2) (2*(↑(2:ℕ):ℝ)*hs L) (moments (2*(↑(2:ℕ):ℝ)) L) l := by
  have H := negTwice_isHermitian L
  let V : Channel 2 := H.eigenvectorUnitary
  let f := H.eigenvalues
  have hv : Vᴴ*V=1 := Unitary.coe_star_mul_self H.eigenvectorUnitary
  have d : negTwice L = V * diagonal (fun i => (f i:ℂ)) * Vᴴ := H.spectral_theorem
  obtain ⟨_,e⟩ := HighAudit.actual_moments L ht V f hv d
  have s := (spectral_trace_moments hv d).2
  have tr : trace (Lᴴ*L) = (hs L:ℂ) := pair_diag L
  rw [dimension_two_moment L ht,tr] at s
  have sq : ∑ i, f i ^ 2 = 8 * hs L ^ 2 := by exact_mod_cast s.symm
  left
  rw [← e,sq]
  push_cast
  exact le_of_eq (by ring)

theorem all_cut {d : ℕ} (hd : 2 ≤ d) (L : SmallMatrix d) (ht : trace L=0) (hn : L≠0)
    (l : ℝ) (h : ((l:ℂ) • (1 : Channel d) - negTwice L).PosSemidef) :
    Cut (2*d-2) (2*d*hs L) (moments (2*d) L) l := by
  rcases (show d=2 ∨ d=3 ∨ 4≤d by omega) with rfl|rfl|hi
  · exact two_cut L ht l
  · exact three_cut L ht hn l h
  exact high_cut hi L ht hn l h

theorem weighted_bound {d : ℕ} (hd : 2 ≤ d) (L : SmallMatrix d)
    (ht : L.trace=0) (hn : L≠0) (w : Index d → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ 1) (sw : ∑ i, w i = 2*(d:ℝ)-2) :
    ∑ i, w i * |(negTwice_isHermitian L).eigenvalues i| ≤ 2*(d:ℝ)*hs L := by
  have H := negTwice_isHermitian L
  let V : Channel d := H.eigenvectorUnitary
  let f := H.eigenvalues
  have hv : Vᴴ*V=1 := Unitary.coe_star_mul_self H.eigenvectorUnitary
  have eq : negTwice L = V * diagonal (fun i => (f i:ℂ)) * Vᴴ := H.spectral_theorem
  let y := fun i => |f i|
  have hm : ∑ i, y i^2 = moments (2*d) L := by
    simp only [y,sq_abs]
    exact (HighAudit.actual_moments L ht V f hv eq).2
  have : NeZero d := ⟨by omega⟩
  obtain ⟨k,_,a⟩ := exists_max_image univ y univ_nonempty
  have top : ∀ i, y i ≤ y k := fun i => a i (mem_univ _)
  have bound := hermitian_scalar_bound H (y k) (fun i => le_trans (le_abs_self (f i)) (top i))
  have hd' : 4 ≤ 2*(d:ℝ) := by exact_mod_cast (show 4 ≤ 2*d by omega)
  apply weighted_cut y w hw hw' (by linarith) sw k top (abs_nonneg _) _ hm
    (all_cut hd L ht hn _ bound)
  have ks := single_le_sum (f:=fun i => y i^2) (fun i _ => sq_nonneg _) (mem_univ k)
  rw [hm] at ks
  have t : 2*(d:ℝ)+6 ≤ (2*(d:ℝ))^2 := by nlinarith only [hd',sq_nonneg (2*(d:ℝ)-4)]
  apply le_of_sq_le_sq _ (mul_nonneg (by linarith) (hs_pos L))
  linarith only [ks,moment_upper L (2*d),
    mul_le_mul_of_nonneg_left (energy_cap L) (show (0:ℝ) ≤ 2*d by linarith),
    mul_le_mul_of_nonneg_right t (sq_nonneg (hs L))]

end C862
#print axioms C862.weighted_bound
