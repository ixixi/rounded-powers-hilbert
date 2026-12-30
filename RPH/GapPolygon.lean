module

public import RPH.GapConsequences

@[expose] public section


/-! Triangular and pentagonal values, allowing rational arguments. -/
noncomputable section
open Polynomial Filter
namespace RPH.Applications

theorem polygon {x : ℝ} (U : Uniform (consecutive x 2)) (a b : ℚ) (ha : a ≠ 0) :
    ∀ᶠ m : ℕ in atTop, ∀ j : ℚ, (gap x m : ℚ) ≠ j * (a*j+b) / 2 := by
  let P : Polynomial ℚ := C (a/2) * X^2 + C (b/2) * X
  have h : 2 ≤ P.natDegree := by
    apply le_natDegree_of_ne_zero
    simp [P, coeff_add, coeff_C_mul, coeff_X_pow, ha]
  filter_upwards [no_polynomial_values U P h] with m hm
  intro j hj
  apply hm j
  rw [hj]
  simp only [P,eval_add,eval_mul,eval_C,eval_pow,eval_X]
  ring

theorem polygonal {x : ℝ} (U : Uniform (consecutive x 2)) :
    ∀ᶠ m : ℕ in atTop, ∀ j : ℚ,
      (gap x m : ℚ) ≠ j * (j+1) / 2 ∧ (gap x m : ℚ) ≠ j * (3*j-1) / 2 := by
  filter_upwards [polygon U 1 1 (by norm_num),polygon U 3 (-1) (by norm_num)] with m ht hp
  intro j
  exact ⟨by simpa using ht j, by simpa [sub_eq_add_neg] using hp j⟩

end RPH.Applications
