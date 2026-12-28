import Mathlib
import TraceMoments

open scoped Matrix ComplexOrder

namespace CB5D

abbrev Index (d : ℕ) := Fin d × Fin d
abbrev SmallMatrix (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev Channel (d : ℕ) := Matrix (Index d) (Index d) ℂ

open MomentAudit (lr lr_entry negTwice)

private theorem lr_adjoint {d : ℕ} (A B : SmallMatrix d) : (lr A B)ᴴ = lr Aᴴ Bᴴ := by
  ext ⟨i, j⟩ ⟨a, b⟩
  simp only [Matrix.conjTranspose_apply, lr_entry, star_mul, mul_comm]

theorem negTwice_scalar_shift {d : ℕ} (L : SmallMatrix d) (c : ℂ) :
    negTwice (L - c • 1) = negTwice L := by
  have hq : (L - c • 1)ᴴ * (L - c • 1) =
      Lᴴ * L - c • Lᴴ - star c • L + (star c * c) • 1 := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_one, smul_sub, smul_smul]
    rw [mul_comm c (star c)]
    abel
  unfold negTwice
  rw [hq]
  ext ⟨i, j⟩ ⟨a, b⟩
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Matrix.add_apply, Matrix.sub_apply, lr_entry, Matrix.smul_apply,
    smul_eq_mul]
  ring

theorem negTwice_isHermitian {d : ℕ} (L : SmallMatrix d) : (negTwice L).IsHermitian := by
  show (negTwice L)ᴴ = negTwice L
  simp only [negTwice, Matrix.conjTranspose_sub, Matrix.conjTranspose_add, lr_adjoint,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one]
  abel

end CB5D
