import RationalViolation

namespace C862

theorem greatest_cutoff {d : ℕ} (hd : 0 < d) : IsGreatest {k : ℕ | Admissible d k} (cutoff d) := by
  refine ⟨cutoff_admissible hd, ?_⟩
  intro k hk
  change Admissible d k at hk
  by_cases h : d = 1
  · simpa [cutoff, h] using hk.1
  simp only [cutoff, h, ite_false]
  by_contra! lo
  exact Rational.violation (by omega : 2 ≤ d) lo hk.1 hk

theorem exact_cutoff : ∃ k : ℕ → ℕ, Computable k ∧
    ∀ d : ℕ, 0 < d → IsGreatest {i : ℕ | Admissible d i} (k d) :=
  ⟨cutoff, cutoff_computable, fun _ hd => greatest_cutoff hd⟩

#print axioms greatest_cutoff
#print axioms exact_cutoff

end C862
