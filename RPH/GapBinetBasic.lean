module

public import Mathlib.NumberTheory.Real.GoldenRatio
public import RPH.EdgeTrace
public import RPH.PointComparison

@[expose] public section


/-! The two powers in the Lucas identity and the nontriviality of the
double covers used for Fibonacci gaps and for the quadratic trace. -/
noncomputable section
open Polynomial RPH.Applications RPH.Covers RPH.Edge
open scoped goldenRatio
namespace RPH.GapBinet

/-- The two distinct roots of the characteristic equation. -/
theorem golden_roots :
    φ ^ 2 - φ - 1 = 0 ∧ ψ ^ 2 - ψ - 1 = 0 ∧ φ ≠ ψ := by
  refine ⟨by rw [Real.goldenRatio_sq]; ring, by rw [Real.goldenConj_sq]; ring, ?_⟩
  exact (Real.goldenConj_neg.trans Real.goldenRatio_pos).ne'

/-- Sum and scaled difference, including the pair of zeroth powers. -/
theorem sum_difference (j : ℕ) :
    φ ^ j + ψ ^ j = 2 * (Nat.fib (j+1) : ℝ) - Nat.fib j ∧
    φ ^ j - ψ ^ j = Real.sqrt 5 * Nat.fib j := by
  rw [← Real.fib_succ_sub_goldenConj_mul_fib, ← Real.fib_succ_sub_goldenRatio_mul_fib]
  constructor
  · linear_combination - (Nat.fib j : ℝ) * Real.goldenRatio_add_goldenConj
  · linear_combination (Nat.fib j : ℝ) * Real.goldenRatio_sub_goldenConj

/-- The Lucas number is written as 2 F_{j+1} - F_j. -/
theorem lucas (j : ℕ) :
    (2 * (Nat.fib (j+1) : ℚ) - Nat.fib j)^2 = 5 * (Nat.fib j : ℚ)^2 + 4 * (-1)^j := by
  obtain ⟨hs,hd⟩ := sum_difference j
  have h₅ : (Real.sqrt 5 * Nat.fib j)^2 = 5 * (Nat.fib j : ℝ)^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  apply Rat.cast_injective (α := ℝ)
  push_cast
  rw [← hs, ← h₅, ← hd, ← Real.goldenRatio_mul_goldenConj, mul_pow]
  ring

/-- A polynomial square in the function field already has a polynomial
square root. This permits restriction to a line without evaluating any
rational function at a pole. -/
theorem nonsquare_generic {k : ℕ} {p : Params k ℚ} (hp : ¬IsSquare p) :
    ¬IsSquare (algebraMap (Params k ℚ) (Functions k ℚ) p) := by
  rintro ⟨t,ht⟩
  have hi : IsIntegral (Params k ℚ) (t ^ 2) := by
    rw [sq, ← ht]
    exact isIntegral_algebraMap
  obtain ⟨u,hu⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (by decide : 0 < 2) hi
  refine hp ⟨u, IsFractionRing.injective (Params k ℚ) (Functions k ℚ) ?_⟩
  rw [map_mul, hu, ht]

/-- A nonsquare gives an irreducible quadratic and a thin image on all
rational points of the base. -/
theorem double_cover {k : ℕ} {p : Params k ℚ}
    (hp : ¬IsSquare (algebraMap (Params k ℚ) (Functions k ℚ) p)) :
    Irreducible (generic (X^2 - C p)) ∧
    (generic (X^2 - C p)).natDegree = 2 ∧
    GeometricThin ℚ {z : Fin k → ℚ | IsSquare (MvPolynomial.eval z p)} := by
  have hi : Irreducible (generic (X^2 - C p)) := by
    rw [generic, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
    exact X_pow_sub_C_irreducible_of_prime Nat.prime_two fun t ht =>
      hp ⟨t, by rw [← ht, sq]⟩
  refine ⟨hi, by rw [generic_degree,natDegree_X_pow_sub_C], Pointwise.comparison.mpr ?_⟩
  apply Pointwise.Test.subset (.cover _ hi (by rw [natDegree_X_pow_sub_C]))
  rintro z ⟨t,ht⟩
  refine ⟨t,?_⟩
  rw [IsRoot.def, Pointwise.pointValue, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C,
    eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero, sq]
  exact ht.symm

/-- The quadratic in the single variable V has two simple roots. -/
theorem simple_roots {c : ℚ} (hc : c ≠ 0) :
    (5 * X^2 + C c).Separable ∧ (5 * X^2 + C c).natDegree = 2 := by
  rw [← map_ofNat (C : ℚ →+* ℚ[X]) 5]
  have he : C 5 * X^2 + C c = C 5 * (X^2 - C (-c/5)) := by
    rw [mul_sub, ← map_mul, show (5 : ℚ) * (-c/5) = -c by ring, map_neg, sub_neg_eq_add]
  constructor
  · rw [he]
    exact Separable.unit_mul ((isUnit_iff_ne_zero.mpr (by norm_num : (5:ℚ) ≠ 0)).map C)
      (separable_X_pow_sub_C _ (by norm_num) (div_ne_zero (neg_ne_zero.mpr hc) (by norm_num)))
  · rw [natDegree_add_C, natDegree_C_mul_X_pow _ _ (by norm_num)]

/-- The section (Y₁,Y₂) = (0,X) sends V to X. A nonconstant
separable polynomial on this section cannot be a square. -/
theorem nonsquare_delta {c : ℚ} (hc : c ≠ 0) :
    ¬IsSquare (algebraMap (Params 2 ℚ) (Functions 2 ℚ) (5 * delta^2 + MvPolynomial.C c)) := by
  apply nonsquare_generic
  intro h
  let f : Params 2 ℚ →ₐ[ℚ] ℚ[X] := MvPolynomial.aeval ![0,X]
  have hf : f delta = X := by simp [f,delta]
  have he : f (MvPolynomial.C c) = C c := MvPolynomial.aeval_C _ _
  have hs := IsSquare.map f h
  rw [map_add, map_mul, map_pow, map_ofNat, hf, he] at hs
  obtain ⟨t,ht⟩ := hs
  obtain ⟨hsep,hd⟩ := simple_roots hc
  have hu := hsep.squarefree t (dvd_of_eq ht.symm)
  exact not_isUnit_of_natDegree_pos _ (by rw [hd]; decide) (ht.symm ▸ hu.mul hu)

/-- Both signs give nonsquares in the actual two-variable function field. -/
theorem fibonacci_nonsquares :
    ¬IsSquare (algebraMap (Params 2 ℚ) (Functions 2 ℚ) (5 * delta^2 + 4)) ∧
    ¬IsSquare (algebraMap (Params 2 ℚ) (Functions 2 ℚ) (5 * delta^2 - 4)) := by
  constructor
  · simpa only [map_ofNat] using nonsquare_delta (by norm_num : (4:ℚ) ≠ 0)
  · simpa only [map_neg,map_ofNat,sub_eq_add_neg] using
      nonsquare_delta (by norm_num : (-4:ℚ) ≠ 0)

/-- The coefficient of the second variable is the unit -1/2. -/
theorem trace_linear :
    traceSquare = MvPolynomial.C (-1/2 : ℚ) *
      (MvPolynomial.X 1 - ((MvPolynomial.X 0 + 1)^2 - 1)) := by
  rw [traceSquare, neg_div, map_neg]
  ring

theorem trace_prime : Prime traceSquare := by
  rw [trace_linear]
  refine prime_mul_iff.mpr (.inr ⟨(isUnit_iff_ne_zero.mpr
    (by norm_num : (-1/2 : ℚ) ≠ 0)).map MvPolynomial.C, shear_prime 1 _ ?_⟩)
  intro f hf
  rw [map_sub, map_pow, map_add, map_one, hf 0 (by decide)]

theorem trace_nonsquare :
    ¬IsSquare (algebraMap (Params 2 ℚ) (Functions 2 ℚ) traceSquare) :=
  nonsquare_generic trace_prime.not_isSquare

end RPH.GapBinet
