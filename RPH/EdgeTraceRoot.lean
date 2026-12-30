module

public import RPH.EdgeBase

@[expose] public section


/-! The quadratic field of the trace of the reciprocal quartic. -/
noncomputable section
open Polynomial IntermediateField
namespace RPH.Edge

def upper : ℝ := (1 + Real.sqrt 13)/2
def lower : ℝ := (1 - Real.sqrt 13)/2

theorem trace_bounds : 2 < upper ∧ -2 < lower ∧ lower < 2 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 13 by norm_num)
  unfold upper lower
  constructor
  · nlinarith [Real.sqrt_nonneg 13]
  · constructor <;> nlinarith [Real.sqrt_nonneg 13]

theorem trace_sum : upper + lower = 1 := by unfold upper lower; ring

theorem trace_product : upper * lower = -3 := by
  unfold upper lower
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 13 by norm_num)]

theorem trace_eq : upper^2 - upper - 3 = 0 := by
  nlinarith [trace_sum,trace_product]

theorem trace_lower_eq : lower^2 - lower - 3 = 0 := by
  nlinarith [trace_sum,trace_product]

theorem trace_field :
    IsIntegral ℤ upper ∧ minpoly ℚ upper = quadratic ℚ 1 (-3) ∧
      (minpoly ℚ upper).natDegree = 2 ∧ Algebra.norm ℚ (AdjoinSimple.gen ℚ upper) = -3 := by
  have hs : Irrational (Real.sqrt 13) := by
    simpa using (irrational_sqrt_natCast_iff (n := 13)).mpr
      (Nat.Prime.prime (by decide : Nat.Prime 13)).not_isSquare
  have hi : Irrational upper := by
    simpa [upper] using (hs.natCast_add 1).div_natCast (m := 2) (by decide)
  simpa only [Int.cast_neg,Int.cast_ofNat] using
    quadratic_data 1 (-3) hi (by push_cast; linarith [trace_eq])

theorem trace_norm : Algebra.norm ℚ ((AdjoinSimple.gen ℚ upper)^2 - 4) = -3 := by
  let y := AdjoinSimple.gen ℚ upper
  have hm : y * (y^2 - 4) = 3 := by
    apply Subtype.ext
    change upper * (upper^2 - 4) = (3:ℝ)
    linear_combination (upper+1) * trace_eq
  have h := congrArg (Algebra.norm ℚ) hm
  have hd := (adjoin.finrank (trace_field.1.tower_top (A := ℚ))).trans trace_field.2.2.1
  have he : Algebra.norm ℚ (3 : ℚ⟮upper⟯) = 9 := by
    have hh := Algebra.norm_natCast (S := ℚ⟮upper⟯) ℚ 3
    rw [hd] at hh
    norm_num at hh
    exact hh
  rw [map_mul,he] at h
  unfold y at h
  rw [trace_field.2.2.2] at h
  linarith

theorem trace_nonsquare : ¬ IsSquare ((AdjoinSimple.gen ℚ upper)^2 - 4) := by
  intro hs
  have h := hs.map (Algebra.norm ℚ)
  rw [trace_norm] at h
  exact (show (-3:ℚ) < 0 by norm_num).not_ge h.nonneg

theorem trace_irreducible :
    Irreducible (X^2 - C (AdjoinSimple.gen ℚ upper) * X + 1) := by
  let y := AdjoinSimple.gen ℚ upper
  let p : Polynomial ℚ⟮upper⟯ := X^2 - C y * X + 1
  have hd : p.natDegree = 2 := by unfold p; compute_degree!
  change Irreducible p
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega : 2 ≤ p.natDegree) (by omega)]
  by_contra h
  obtain ⟨r,hr⟩ := Multiset.exists_mem_of_ne_zero h
  have hr' := (mem_roots (show p ≠ 0 by intro h0; simp [h0] at hd)).mp hr
  simp only [p,IsRoot.def,eval_add,eval_sub,eval_pow,eval_X,eval_mul,eval_C,eval_one] at hr'
  apply trace_nonsquare
  refine ⟨2*r-y,?_⟩
  change y^2 - 4 = (2*r-y)*(2*r-y)
  linear_combination -4 * hr'

end RPH.Edge
