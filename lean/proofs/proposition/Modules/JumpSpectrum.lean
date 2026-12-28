import Generator

open scoped Matrix ComplexOrder

namespace CB5D

open MomentAudit (negTwice)

theorem spectral_trace_moments {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A U : Matrix ι ι ℂ} {a : ι → ℝ} (hU : Uᴴ * U = 1)
    (hA : A = U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ) :
    A.trace = (↑(∑ i, a i) : ℂ) ∧ (A * A).trace = (↑(∑ i, (a i)^2) : ℂ) := by
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i => (a i : ℂ))
  change A = U * D * Uᴴ at hA
  have htrace (B : Matrix ι ι ℂ) : (U * B * Uᴴ).trace = B.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  constructor
  · rw [hA, htrace, Matrix.trace_diagonal, Complex.ofReal_sum]
  · have hmul : (U * D * Uᴴ) * (U * D * Uᴴ) = U * (D * D) * Uᴴ := calc
      _ = U * D * (Uᴴ * U) * D * Uᴴ := by noncomm_ring
      _ = _ := by rw [hU, Matrix.mul_one, Matrix.mul_assoc U D D]
    rw [hA, hmul, htrace]
    dsimp only [D]
    simp only [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.ofReal_sum,
      Complex.ofReal_mul, pow_two]

theorem hermitian_scalar_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (x : ℝ) (hx : ∀ i, hA.eigenvalues i ≤ x) :
    ((x : ℂ) • (1 : Matrix ι ι ℂ) - A).PosSemidef := by
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
  have hu : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hdiag : A = U * D * Uᴴ := hA.spectral_theorem
  have h : ((x : ℂ) • (1 : Matrix ι ι ℂ) - D).PosSemidef := by
    have hD : (x : ℂ) • (1 : Matrix ι ι ℂ) - D =
        Matrix.diagonal (fun i => ((x - hA.eigenvalues i : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [D]
      · simp [D, hij]
    rw [hD, Matrix.posSemidef_diagonal_iff]
    intro i
    exact_mod_cast sub_nonneg.mpr (hx i)
  have hp := h.mul_mul_conjTranspose_same U
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hu, ← hdiag] at hp
  exact hp

theorem two_trace_square (Q : SmallMatrix 2) : (Q * Q).trace + 2 * Q.det = Q.trace ^ 2 := by
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem two_traceless_trace_square (L : SmallMatrix 2) (hL : L.trace = 0) :
    (L * L).trace = -2 * L.det := by
  rw [Matrix.trace_fin_two] at hL
  have hz : L 1 1 = -L 0 0 := by
    apply eq_neg_iff_add_eq_zero.mpr
    rwa [add_comm]
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hz]
  ring

end CB5D
