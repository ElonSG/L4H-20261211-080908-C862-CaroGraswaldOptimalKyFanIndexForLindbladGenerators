import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

open Matrix
open scoped BigOperators ComplexOrder

namespace C862

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def Frame (u : κ → ι → ℂ) : Matrix ι κ ℂ := fun i a => u a i

omit [Fintype κ] [DecidableEq ι] in
theorem frame_orthogonal (u : κ → ι → ℂ)
    (h : ∀ a b, (∑ i, star (u a i) * u b i) = if a = b then 1 else 0) :
    (Frame u)ᴴ * Frame u = 1 := by
  ext a b
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Frame] using h a b

omit [DecidableEq ι] [DecidableEq κ] in
theorem overlap_trace (u v : κ → ι → ℂ) (A : Matrix ι ι ℂ) :
    ((Frame u)ᴴ * A * Frame v).trace.re =
      ∑ a, (∑ i, ∑ j, star (u a i) * A i j * v a j).re := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Frame,
    Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact Finset.sum_comm

theorem real_product_le (a : ℝ) (u v : ℂ) :
    (star u * (a : ℂ) * v).re ≤ |a| * (Complex.normSq u + Complex.normSq v) / 2 := by
  have h := Complex.re_le_norm (star u * (a : ℂ) * v)
  rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs] at h
  rw [← Complex.sq_norm, ← Complex.sq_norm]
  nlinarith only [h, mul_nonneg (abs_nonneg a) (sq_nonneg (‖u‖ - ‖v‖))]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
private theorem gram_row (U : Matrix ι κ ℂ) (i : ι) :
    (U * Uᴴ) i i = (↑(∑ a, Complex.normSq (U i a)) : ℂ) := by
  rw [Complex.ofReal_sum]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj]

omit [DecidableEq ι] in
theorem column_mass (U : Matrix ι κ ℂ) (hU : Uᴴ * U = 1) :
    ∑ i, ∑ a, Complex.normSq (U i a) = (Fintype.card κ : ℝ) := by
  rw [Finset.sum_comm]
  have h (a : κ) : ∑ i, Complex.normSq (U i a) = 1 := by
    have e := gram_row Uᴴ a
    rw [Matrix.conjTranspose_conjTranspose, hU, Matrix.one_apply_eq] at e
    have er := congrArg Complex.re e.symm
    simpa only [Matrix.conjTranspose_apply, Complex.star_def, Complex.normSq_conj, Complex.ofReal_re,
      Complex.one_re] using er
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

theorem row_mass (U : Matrix ι κ ℂ) (hU : Uᴴ * U = 1) (i : ι) :
    ∑ a, Complex.normSq (U i a) ≤ 1 := by
  let P := U * Uᴴ
  have hP : Pᴴ = P := by simp [P, Matrix.conjTranspose_mul]
  have hPP : P * P = P := by
    calc
      _ = U * (Uᴴ * U) * Uᴴ := by simp only [P, Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.mul_one]
  have hp : (1 - P).PosSemidef := by
    convert Matrix.posSemidef_self_mul_conjTranspose (1 - P) using 1
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPP]
    abel
  have e : 0 ≤ (1 - P) i i := hp.diag_nonneg
  dsimp only [P] at e
  rw [Matrix.sub_apply, Matrix.one_apply_eq, gram_row U i] at e
  exact sub_nonneg.mp (by simpa only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]
    using (Complex.nonneg_iff.mp e).1)

noncomputable def rowWeight (U V : Matrix ι κ ℂ) (i : ι) : ℝ :=
  ((∑ a, Complex.normSq (U i a)) + ∑ a, Complex.normSq (V i a)) / 2

theorem row_weight_spec (U V : Matrix ι κ ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    (∀ i, 0 ≤ rowWeight U V i) ∧ (∀ i, rowWeight U V i ≤ 1) ∧
      ∑ i, rowWeight U V i = (Fintype.card κ : ℝ) := by
  refine ⟨fun i => ?_, fun i => ?_, ?_⟩
  · unfold rowWeight
    exact div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
      (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)) (by norm_num)
  · unfold rowWeight
    linarith only [row_mass U hU i, row_mass V hV i]
  · simp only [rowWeight, ← Finset.sum_div, Finset.sum_add_distrib, column_mass U hU, column_mass V hV]
    ring

omit [DecidableEq κ] in
theorem diagonal_overlap_bound (U V : Matrix ι κ ℂ) (f : ι → ℝ) :
    (Uᴴ * diagonal (fun i => (f i : ℂ)) * V).trace.re ≤ ∑ i, rowWeight U V i * |f i| := by
  calc
    _ = ∑ i, ∑ a, (star (U i a) * (f i : ℂ) * V i a).re := by
      simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
      calc
        _ = ∑ a, ∑ i, (star (U i a) * (f i : ℂ) * V i a).re := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Matrix.mul_apply, Complex.re_sum]
          simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
        _ = _ := Finset.sum_comm
    _ ≤ ∑ i, ∑ a, |f i| * (Complex.normSq (U i a) + Complex.normSq (V i a)) / 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => real_product_le _ _ _
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib, rowWeight]
      ring

theorem spectral_frame_bound (U V : Matrix ι κ ℂ) (W : Matrix ι ι ℂ) (f : ι → ℝ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hW : W * Wᴴ = 1) {bound : ℝ}
    (test : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → (∀ i, w i ≤ 1) →
      (∑ i, w i = (Fintype.card κ : ℝ)) → ∑ i, w i * |f i| ≤ bound) :
    (Uᴴ * (W * diagonal (fun i => (f i : ℂ)) * Wᴴ) * V).trace.re ≤ bound := by
  let U' := Wᴴ * U
  let V' := Wᴴ * V
  have hmul (X : Matrix ι κ ℂ) (hX : Xᴴ * X = 1) : (Wᴴ * X)ᴴ * (Wᴴ * X) = 1 := by
    calc
      _ = Xᴴ * (W * Wᴴ) * X := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hW, Matrix.mul_one, hX]
  have hspec := row_weight_spec U' V' (hmul U hU) (hmul V hV)
  have ht := test (rowWeight U' V') hspec.1 hspec.2.1 hspec.2.2
  have he : Uᴴ * (W * diagonal (fun i => (f i : ℂ)) * Wᴴ) * V =
      U'ᴴ * diagonal (fun i => (f i : ℂ)) * V' := by
    simp only [U', V', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [he]
  exact (diagonal_overlap_bound U' V' f).trans ht

#print axioms spectral_frame_bound

end C862
