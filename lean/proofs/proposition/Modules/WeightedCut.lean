import Mathlib
open Finset
noncomputable section
namespace C862

variable {ι : Type} [Fintype ι]
theorem variance (y w : ι → ℝ) (a : ∀ i, 0 ≤ w i) (b : ∀ i, w i ≤ 1)
    (k : ι) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ y k) :
    (y k-x)^2 ≤ (∑ i, y i ^ 2) - 2*x*(∑ i, w i*y i) + x^2*(∑ i, w i) := by
  let q := fun i => y i ^ 2 - 2*x*(w i*y i) + x^2*w i
  have pos (i : ι) (_ : i ∈ univ) : 0 ≤ q i := by
    unfold q
    linarith only [mul_nonneg (a i) (sq_nonneg (y i-x)),
      mul_nonneg (sub_nonneg.mpr (b i)) (sq_nonneg (y i))]
  have at_k : (y k-x)^2 ≤ q k := by
    unfold q
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr (b k)) hx)
      (show 0 ≤ 2*y k-x by linarith)]
  have t := at_k.trans (single_le_sum pos (mem_univ k))
  simpa only [q,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum] using t

def Cut (n T M l : ℝ) : Prop :=
  n*M ≤ T^2 ∨ (n-1)*(M-l^2) ≤ (T-l)^2

theorem weighted_cut (y w : ι → ℝ) (a : ∀ i, 0 ≤ w i) (b : ∀ i, w i ≤ 1)
    {n T M : ℝ} (hn : 1 < n) (h : ∑ i, w i = n) (k : ι) (top : ∀ i, y i ≤ y k)
    (hl : 0 ≤ y k) (ht : y k ≤ T) (hm : ∑ i, y i^2 = M) (c : Cut n T M (y k)) :
    ∑ i, w i*y i ≤ T := by
  let A := ∑ i, w i*y i
  by_contra! fail
  change T < A at fail
  have bound : A ≤ n*y k := by
    rw [← h,Finset.sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (top i) (a i)
  have key (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ y k) :
      (y k-x)^2 ≤ M - 2*x*A + x^2*n := by
    rw [← hm, ← h]
    exact variance y w a b k x hx hx'
  rcases c with c|c
  · have np : 0 < n := by linarith
    let r := A/n
    have e : r*n=A := div_mul_cancel₀ _ np.ne'
    have ra := key r (div_nonneg (by linarith) np.le)
      ((div_le_iff₀ np).mpr (by linarith))
    have g : A^2 ≤ n*M := by
      have s : 0 ≤ M - 2*r*A + r^2*n := (sq_nonneg _).trans ra
      linarith only [mul_nonneg np.le s,sq_nonneg (r*n-A),congrArg (fun x => x^2) e,
        congrArg (fun x => x*A) e]
    nlinarith only [g,c,mul_pos (sub_pos.mpr fail) (show 0 < A+T by linarith)]
  have np : 0 < n-1 := by linarith
  let r := (A-y k)/(n-1)
  have e : r*(n-1)=A-y k := div_mul_cancel₀ _ np.ne'
  have ra := key r (div_nonneg (by linarith) np.le)
    ((div_le_iff₀ np).mpr (by linarith))
  have g : (A-y k)^2 ≤ (n-1)*(M-y k^2) := by
    linarith only [mul_le_mul_of_nonneg_left ra np.le,
      congrArg (fun x => x^2) e,congrArg (fun x => x*(A-y k)) e]
  linarith only [g,c,mul_pos (sub_pos.mpr fail) (show 0 < A+T-2*y k by linarith)]

end C862
#print axioms C862.weighted_cut
