import High.Envelope
open Matrix Finset General4
noncomputable section
namespace Residual

theorem upper_purity {N P S : ℝ} (hN : 0 ≤ N)
    (hp : P ≤ 703/1000*N) (hs : S ≤ P*N) (hs' : S ≤ P^2+(N-P)^2) :
    S ≤ 7/12*N^2 := by
  rcases le_total P (N/2) with a|a
  · linarith only [hs,mul_le_mul_of_nonneg_right a hN,sq_nonneg N]
  have t : 0 ≤ 703/1000*N+P-N := by linarith
  linarith only [hs',mul_nonneg (sub_nonneg.mpr hp) t,sq_nonneg N]

theorem outer {h N P S M : ℝ} (hh : 8 ≤ h) (hN : 0 ≤ N)
    (hp : P ≤ 703/1000*N) (hs : S ≤ P*N) (hs' : S ≤ P^2+(N-P)^2)
    (hm : M ≤ h*S+6*N^2) : (h-2)*M ≤ (h*N)^2 := by
  have L := upper_purity hN hp hs hs'
  have r : M ≤ (7/12*h+6)*N^2 := by
    linarith only [hm,mul_le_mul_of_nonneg_left L (by linarith : 0 ≤ h)]
  linarith only [mul_le_mul_of_nonneg_left r (show 0 ≤ h-2 by linarith),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 5*h-18 by linarith)) (sq_nonneg N)]

theorem moment_upper {n : Type} [Fintype n] (L : M n) (h : ℝ) :
    moments h L ≤ h*energy L+6*(Residual.hs L)^2 := by
  unfold moments
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (square_trace L) 2]

theorem combined {n : Type} [Fintype n] (L : M n) {h P l : ℝ}
    (hdim : h=8 ∨ 10 ≤ h)
    (hs : energy L ≤ P*Residual.hs L) (hs' : energy L ≤ P^2+(Residual.hs L-P)^2)
    (lower : closeRange h (Residual.hs L) (Residual.hs L-P) → 0 ≤ budget h (Residual.hs L) l (moments h L)) :
    (h-2)*moments h L ≤ (h*Residual.hs L)^2 ∨
      (h-3)*(moments h L-l^2) ≤ (h*Residual.hs L-l)^2 := by
  have high : 8 ≤ h := by rcases hdim with e|e <;> linarith
  rcases le_total P (703/1000*Residual.hs L) with a|a
  · exact .inl (outer high (hs_pos L) a hs hs' (moment_upper L h))
  have close : closeRange h (Residual.hs L) (Residual.hs L-P) := by
    rcases hdim with e|e
    · exact .inl ⟨e,by linarith⟩
    exact .inr ⟨e,by linarith [hs_pos L]⟩
  have b := lower close
  unfold budget quadratic at b
  exact .inr (by linarith only [b])

end Residual
