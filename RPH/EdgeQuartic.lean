module

public import RPH.EdgeTraceRoot

@[expose] public section


/-! The largest real root and irreducibility of the reciprocal quartic. -/
noncomputable section
open Polynomial IntermediateField
namespace RPH.Edge

def quartic (R : Type) [CommRing R] : R[X] :=
  X^4 + (-X^3 - X^2 - X + 1)

def largest : ℝ := (upper + Real.sqrt (upper^2 - 4))/2

theorem largest_gt : 1 < largest := by
  unfold largest
  linarith [trace_bounds.1,Real.sqrt_nonneg (upper^2 - 4)]

theorem largest_eq : largest^2 - upper*largest + 1 = 0 := by
  have hp : 0 ≤ upper^2 - 4 := by nlinarith [trace_bounds.1]
  unfold largest
  nlinarith [Real.sq_sqrt hp]

theorem largest_trace : largest + largest⁻¹ = upper := by
  have hn := (zero_lt_one.trans largest_gt).ne'
  field_simp
  nlinarith [largest_eq]

theorem trace_factorization (x : ℝ) :
    x^4 - x^3 - x^2 - x + 1 =
      (x^2 - upper*x + 1) * (x^2 - lower*x + 1) := by
  linear_combination (x^3+x) * trace_sum - x^2 * trace_product

theorem largest_zero : largest^4 - largest^3 - largest^2 - largest + 1 = 0 := by
  rw [trace_factorization,largest_eq,zero_mul]

theorem lower_no_real (x : ℝ) : x^2 - lower*x + 1 ≠ 0 := by
  have h := trace_bounds.2
  nlinarith [sq_nonneg (2*x-lower)]

theorem largest_spec : IsGreatest {x : ℝ | x^4 - x^3 - x^2 - x + 1 = 0} largest := by
  refine ⟨largest_zero,fun x hx => ?_⟩
  change x^4 - x^3 - x^2 - x + 1 = 0 at hx
  rw [trace_factorization] at hx
  replace hx := (mul_eq_zero.mp hx).resolve_right (lower_no_real _)
  have hi : 0 < largest := zero_lt_one.trans largest_gt
  have hh : (x-largest)*(x-largest⁻¹) = 0 := by
    rw [← largest_trace] at hx
    linear_combination hx + mul_inv_cancel₀ hi.ne'
  rcases mul_eq_zero.mp hh with h|h
  · exact (sub_eq_zero.mp h).le
  · rw [sub_eq_zero.mp h]
    exact ((inv_lt_one_of_one_lt₀ largest_gt).trans largest_gt).le

theorem quartic_shape (R : Type) [CommRing R] [Nontrivial R] :
    (quartic R).Monic ∧ (quartic R).natDegree = 4 := by
  unfold quartic
  refine ⟨monic_X_pow_add ?_,?_⟩
  · compute_degree!
  · compute_degree!

theorem largest_integral : IsIntegral ℤ largest := by
  refine ⟨_,(quartic_shape ℤ).1,show aeval largest (quartic ℤ) = 0 from ?_⟩
  simp only [quartic,map_add,map_sub,map_pow,map_neg,map_one,aeval_X]
  linear_combination largest_zero

theorem largest_outside : largest ∉ ℚ⟮upper⟯ := by
  intro h
  let t : ℚ⟮upper⟯ := ⟨largest,h⟩
  apply trace_irreducible.not_isRoot_of_natDegree_ne_one
    (by have : (X^2 - C (AdjoinSimple.gen ℚ upper) * X + 1).natDegree = 2 := by compute_degree!
        omega) (x := t)
  rw [IsRoot.def,eval_add,eval_sub,eval_pow,eval_X,eval_mul,eval_C,eval_X,eval_one]
  apply Subtype.ext
  exact largest_eq

theorem quartic_minpoly : minpoly ℚ largest = quartic ℚ := by
  have hi : IsIntegral ℚ largest := largest_integral.tower_top
  have hu : IsIntegral ℚ upper := trace_field.1.tower_top
  let := adjoin.finiteDimensional hi
  have hs : ℚ⟮upper⟯ ≤ ℚ⟮largest⟯ := by
    apply adjoin_simple_le_iff.mpr
    rw [← largest_trace]
    have h := mem_adjoin_simple_self ℚ largest
    exact add_mem h (inv_mem h)
  have hdiv := finrank_dvd_of_le_right hs
  have hn : ¬Module.finrank ℚ ℚ⟮largest⟯ ≤ Module.finrank ℚ ℚ⟮upper⟯ := by
    intro he
    exact largest_outside (by rw [eq_of_le_of_finrank_le hs he]; exact mem_adjoin_simple_self _ _)
  rw [adjoin.finrank hi,adjoin.finrank hu,trace_field.2.2.1] at hdiv hn
  apply exact_minpoly (quartic_shape ℚ).1
  · simp only [quartic,map_add,map_sub,map_pow,map_neg,map_one,aeval_X]
    linear_combination largest_zero
  · rw [(quartic_shape ℚ).2]
    omega

theorem quartic_irreducible : Irreducible (quartic ℚ) := by
  rw [← quartic_minpoly]
  exact minpoly.irreducible largest_integral.tower_top

end RPH.Edge
