import WeightedFrames
import WeightedBound

open Matrix CB5D
open MomentAudit (negTwice lr_entry)
open scoped BigOperators ComplexOrder

noncomputable section
namespace C862

def gramEntry {d : ℕ} (L : SmallMatrix d) (i j : Fin d) : ℂ :=
  ∑ a, star (L a i) * L a j

def frozenB {d : ℕ} (L : SmallMatrix d) : Channel d := fun row column =>
  star (L row.1 column.1) * L row.2 column.2 +
    L column.1 row.1 * star (L column.2 row.2) -
    (if row.1 = column.1 then 1 else 0) * gramEntry L row.2 column.2 -
    star (gramEntry L row.1 column.1) * (if row.2 = column.2 then 1 else 0)

def mass {d : ℕ} (L : SmallMatrix d) : ℝ := ∑ i, ∑ j, Complex.normSq (L i j)

def Orthonormal {d k : ℕ} (u : Fin k → Index d → ℂ) : Prop :=
  ∀ a b, (∑ i, star (u a i) * u b i) = if a = b then 1 else 0

def score {d k : ℕ} (L : SmallMatrix d) (u v : Fin k → Index d → ℂ) : ℝ :=
  ∑ a, (∑ i, ∑ j, star (u a i) * frozenB L i j * v a j).re

def Admissible (d k : ℕ) : Prop := k ≤ d * d ∧
  ∀ (L : SmallMatrix d) (u v : Fin k → Index d → ℂ),
    Orthonormal u → Orthonormal v → score L u v ≤ 2 * (d : ℝ) * mass L

theorem frozenB_eq {d : ℕ} (L : SmallMatrix d) : frozenB L = -negTwice (L.map star) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  have h (x y : Fin d) : ((L.map star)ᴴ * L.map star) x y = star (gramEntry L x y) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, gramEntry,
      star_sum, star_mul, star_star, mul_comm]
  have h' : star (gramEntry L l j) = gramEntry L j l := by
    simp only [gramEntry, star_sum, star_mul, star_star, mul_comm]
  simp only [frozenB, negTwice, Matrix.neg_apply, Matrix.sub_apply, Matrix.add_apply, lr_entry,
    Matrix.map_apply, Matrix.conjTranspose_apply, star_star, Matrix.one_apply, h, h']
  rw [show (if l = j then (1 : ℂ) else 0) = if j = l then 1 else 0 by
    by_cases h : l = j
    · subst l; simp
    · simp [h, Ne.symm h]]
  ring

theorem mass_hs {d : ℕ} (L : SmallMatrix d) : mass L = Residual.hs L := by
  simp only [mass, Residual.hs_sum, Complex.normSq_eq_norm_sq]

theorem mass_conj {d : ℕ} (L : SmallMatrix d) : mass (L.map star) = mass L := by
  simp only [mass, Matrix.map_apply, Complex.star_def, Complex.normSq_conj]

def center {d : ℕ} (L : SmallMatrix d) : SmallMatrix d := L - (L.trace / (d : ℂ)) • 1

theorem center_trace {d : ℕ} (hd : 0 < d) (L : SmallMatrix d) : (center L).trace = 0 := by
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [center, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
    Fintype.card_fin, div_mul_cancel₀ _ hd0, sub_self]

theorem center_hs_le {d : ℕ} (hd : 0 < d) (L : SmallMatrix d) :
    Residual.hs (center L) ≤ Residual.hs L := by
  let M := center L
  let c := L.trace / (d : ℂ)
  have ht : M.trace = 0 := center_trace hd L
  have heq : L = M + c • 1 := by dsimp only [M, center, c]; abel
  have hn : (Lᴴ * L).trace = (Mᴴ * M).trace + ((Complex.normSq c * d : ℝ) : ℂ) := by
    conv_lhs => rw [heq]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_conjTranspose,
      Matrix.trace_one, Fintype.card_fin, ht, star_zero, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_natCast]
    rw [← Complex.mul_conj]
    rw [Complex.star_def]
    ring
  have hr := congrArg Complex.re hn
  simp only [Complex.add_re, Complex.ofReal_re] at hr
  change (Mᴴ * M).trace.re ≤ (Lᴴ * L).trace.re
  linarith only [hr, mul_nonneg (Complex.normSq_nonneg c) (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]

theorem center_negTwice {d : ℕ} (L : SmallMatrix d) : negTwice (center L) = negTwice L :=
  negTwice_scalar_shift L _

def cutoff (d : ℕ) : ℕ := if d = 1 then 1 else 2 * d - 2

theorem cutoff_computable : Computable cutoff := by
  unfold cutoff
  have eqOne : PrimrecPred (fun d : ℕ => d = 1) := Primrec.eq.comp Primrec.id (Primrec.const 1)
  have arith : Primrec (fun d : ℕ => 2 * d - 2) :=
    Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 2)
  exact (Primrec.ite eqOne (Primrec.const 1) arith).to_comp

theorem cutoff_admissible {d : ℕ} (hd : 0 < d) : Admissible d (cutoff d) := by
  classical
  refine ⟨?_, ?_⟩
  · by_cases h : d = 1
    · simp [cutoff, h]
    · simp only [cutoff, h, ite_false]
      have p := Nat.mul_le_mul_right d (show 2 ≤ d by omega)
      omega
  intro L u v hu hv
  let M := center (L.map star)
  have hM : M.trace = 0 := center_trace hd _
  have hnorm : Residual.hs M ≤ mass L := by
    rw [← mass_conj L, mass_hs]
    exact center_hs_le hd _
  have hb : frozenB L = -negTwice M := by
    change frozenB L = -negTwice (center (L.map star))
    rw [frozenB_eq, center_negTwice]
  by_cases hz : M = 0
  · rw [hz] at hb
    have hzero : negTwice (0 : SmallMatrix d) = 0 := by simp [negTwice, MomentAudit.lr]
    unfold score
    simp only [hb, hzero, neg_zero, Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero,
      Complex.zero_re]
    exact mul_nonneg (by positivity) (by
      unfold mass
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
  have hd' : 2 ≤ d := by
    by_contra! h
    have hd1 : d = 1 := by omega
    subst d
    apply hz
    ext i j
    have h1 : M 0 0 = 0 := by simpa [Matrix.trace, Fin.sum_univ_one] using hM
    simpa [Subsingleton.elim i (0 : Fin 1), Subsingleton.elim j (0 : Fin 1)] using h1
  let H := negTwice_isHermitian M
  let W : Channel d := H.eigenvectorUnitary
  let f := H.eigenvalues
  have hW : W * Wᴴ = 1 := Unitary.coe_mul_star_self H.eigenvectorUnitary
  have hs : negTwice M = W * diagonal (fun i => (f i : ℂ)) * Wᴴ := H.spectral_theorem
  have hs' : frozenB L = W * diagonal (fun i => ((-f i : ℝ) : ℂ)) * Wᴴ := by
    have he : diagonal (fun i => ((-f i : ℝ) : ℂ)) = -diagonal (fun i => (f i : ℂ)) := by
      ext i j
      by_cases h : i = j <;> simp [h]
    rw [hb, hs, he, Matrix.mul_neg, Matrix.neg_mul]
  unfold score
  rw [← overlap_trace, hs']
  apply spectral_frame_bound _ _ W (fun i => -f i) (frame_orthogonal u hu) (frame_orthogonal v hv) hW
  intro w hw hw' sw
  have hc : (Fintype.card (Fin (cutoff d)) : ℝ) = 2 * (d : ℝ) - 2 := by
    have hd1 : d ≠ 1 := by omega
    simp only [Fintype.card_fin, cutoff, hd1, ite_false, Nat.cast_sub (by omega : 2 ≤ 2 * d)]
    push_cast
    ring
  rw [hc] at sw
  simp only [abs_neg]
  exact (weighted_bound hd' M hM hz w hw hw' sw).trans
    (mul_le_mul_of_nonneg_left hnorm (by positivity))

#print axioms cutoff_admissible

end C862
