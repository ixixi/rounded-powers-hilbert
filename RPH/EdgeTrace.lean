module

public import RPH.EdgeQuadratic
public import RPH.Applications

@[expose] public section


/-! The fixed thin sets containing all the indicated positive times. -/
noncomputable section
open Polynomial RPH.Covers
namespace RPH.Edge

def squareSet {k : ℕ} (p : Params k ℚ) : Set (Fin k → ℚ) :=
  coords ℚ '' {u : Fin k → ℤ | IsSquare (MvPolynomial.eval (coords ℚ u) p)}

theorem square_test {k : ℕ} (p : Params k ℚ) (v : Fin k → ℚ)
    (hv : ¬ IsSquare (MvPolynomial.eval v p)) :
    ¬ IsSquare (algebraMap (Params k ℚ) (Functions k ℚ) p) ∧
      GeometricThin ℚ (squareSet p) := by
  have hi := Applications.generic_quadratic p v hv
  constructor
  · rw [generic,Polynomial.map_sub,Polynomial.map_pow,map_X,map_C] at hi
    rintro ⟨t,ht⟩
    exact (X_pow_sub_C_irreducible_iff_of_prime Nat.prime_two).mp hi t
      (by rw [sq,← ht])
  · apply extension
    refine .subset (.cover _ hi (by rw [natDegree_X_pow_sub_C])) ?_
    rintro u ⟨t,ht⟩
    refine ⟨t,?_⟩
    rw [IsRoot.def,specialize,Polynomial.map_sub,Polynomial.map_pow,map_X,map_C,
      eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero,sq]
    exact ht.symm

def traceSquare : Params 2 ℚ :=
  MvPolynomial.C (1/2:ℚ) * ((MvPolynomial.X 0 + 1)^2 - (MvPolynomial.X 1 + 1))

theorem sqrt_three_trace (n : ℕ) (hn : 0 < n) :
    (⌊(1+Real.sqrt 3)^(2*n)⌋:ℝ)+1 =
      (1+Real.sqrt 3)^(2*n) + (1-Real.sqrt 3)^(2*n) := by
  have hd := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  exact Examples.even_trace_floor _ _ 2 (-2)
    (by push_cast; ring) (by push_cast; nlinarith) (by nlinarith)
    (by nlinarith [Real.sqrt_nonneg 3]) n hn

theorem sqrt_three_square :
    ¬ IsSquare (algebraMap (Params 2 ℚ) (Functions 2 ℚ) traceSquare) ∧
    GeometricThin ℚ (squareSet traceSquare) ∧
    ∀ n : ℕ, 0 < n →
      coords ℚ (floorSeq (consecutive (1+Real.sqrt 3) 2) (2*n)) ∈ squareSet traceSquare := by
  obtain ⟨hn,ht⟩ := square_test traceSquare ![0,-4] (by norm_num [traceSquare])
  refine ⟨hn,ht,fun n h => Set.mem_image_of_mem _ ?_⟩
  refine ⟨(2:ℚ)^n,?_⟩
  have he := congrArg (Int.cast : ℤ → ℚ) (Examples.sqrt_three_obstruction n h)
  push_cast at he
  simp [traceSquare,coords,floorSeq_consecutive]
  linarith

theorem golden_trace (n : ℕ) (hn : 0 < n) :
    ∃ z : ℤ, (z:ℝ) = Real.goldenRatio^(2*n) + (Real.goldenRatio⁻¹)^(2*n) ∧
      ⌊Real.goldenRatio^(4*n)⌋ + 3 = z^2 := by
  have hsum : Real.goldenRatio + Real.goldenConj = (1:ℤ) := by
    simp
  have hprod : Real.goldenRatio * Real.goldenConj = (-1:ℤ) := by
    simp
  obtain ⟨z,hz⟩ := Examples.integral_trace _ _ 1 (-1) hsum hprod (2*n)
  refine ⟨z,?_,?_⟩
  · rw [Real.inv_goldenRatio,pow_mul (-Real.goldenConj),neg_sq,← pow_mul,hz]
  · have hf := Examples.even_trace_floor _ _ 1 (-1) hsum hprod
      Real.neg_one_lt_goldenConj Real.goldenConj_neg (2*n) (by omega)
    have hp : Real.goldenRatio^(2*n) * Real.goldenConj^(2*n) = 1 := by
      rw [← mul_pow,Real.goldenRatio_mul_goldenConj,pow_mul]
      norm_num
    apply Int.cast_injective (α := ℝ)
    push_cast
    rw [← hz,show 4*n = 2*(2*n) by omega]
    rw [show Real.goldenRatio^(2*(2*n)) = (Real.goldenRatio^(2*n))^2 by ring,
        show Real.goldenConj^(2*(2*n)) = (Real.goldenConj^(2*n))^2 by ring] at hf
    rw [show Real.goldenRatio^(2*(2*n)) = (Real.goldenRatio^(2*n))^2 by ring]
    nlinarith

theorem golden_square :
    GeometricThin ℚ (squareSet (MvPolynomial.X (0:Fin 1) + 3)) ∧
    ∀ n : ℕ, 0 < n →
      coords ℚ (floorSeq (consecutive Real.goldenRatio 1) (4*n)) ∈
        squareSet (MvPolynomial.X (0:Fin 1) + 3) := by
  refine ⟨(square_test _ ![0] (by norm_num)).2,fun n h => Set.mem_image_of_mem _ ?_⟩
  obtain ⟨z,-,hz⟩ := golden_trace n h
  refine ⟨(z:ℚ),?_⟩
  simp [coords,floorSeq_consecutive]
  rw [← sq]
  have he := congrArg (Int.cast : ℤ → ℚ) hz
  push_cast at he
  exact he

end RPH.Edge
