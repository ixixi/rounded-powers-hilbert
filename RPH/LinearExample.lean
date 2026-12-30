module

public import RPH.LinearSpecialization
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

@[expose] public section


/-! Rational independence before taking polynomial parts in the last example. -/
noncomputable section
open Polynomial
namespace RPH.Specialization

theorem independent_functions :
    LinearIndependent ℚ (fun i : Option (Fin 2) => i.elim (1 : RatFunc ℚ)
      ![RatFunc.X,RatFunc.X + RatFunc.X⁻¹]) := by
  rw [Fintype.linearIndependent_iff]
  intro v hv
  let a := v none
  let b := v (some 0)
  let c := v (some 1)
  rw [Fintype.sum_option, Fin.sum_univ_two] at hv
  have he (u : ℚ) : algebraMap ℚ (RatFunc ℚ) u = RatFunc.C u := DFunLike.congr_fun (Subsingleton.elim _ _) u
  simp only [Algebra.smul_def,he,Option.elim,mul_one] at hv
  change RatFunc.C a + (RatFunc.C b * RatFunc.X + RatFunc.C c * (RatFunc.X + RatFunc.X⁻¹)) = 0 at hv
  have h : C a * X + (C b * X^2 + C c * (X^2+1)) = (0 : ℚ[X]) := by
    apply RatFunc.algebraMap_injective ℚ
    simp only [map_zero,map_add,map_mul,map_pow,map_one,RatFunc.algebraMap_C,RatFunc.algebraMap_X]
    have hv' := congrArg (fun z : RatFunc ℚ => z * RatFunc.X) hv
    simp only [add_mul,mul_assoc,inv_mul_cancel₀ (show (RatFunc.X : RatFunc ℚ) ≠ 0 from RatFunc.X_ne_zero),zero_mul] at hv'
    linear_combination hv'
  have h0 := congrArg (fun p : ℚ[X] => p.eval 0) h
  have h1 := congrArg (fun p : ℚ[X] => p.eval 1) h
  have h2 := congrArg (fun p : ℚ[X] => p.eval (-1)) h
  norm_num [a,b,c] at h0 h1 h2
  rintro (_|i)
  · linarith
  · fin_cases i <;> simp <;> linarith

theorem same_parts : ((X^2+1) / X : ℚ[X]) = X := by
  have h := EuclideanDomain.mod_add_div (X^2+1 : ℚ[X]) X
  rw [← modByMonic_eq_mod _ monic_X,modByMonic_X] at h
  simp only [eval_add,eval_pow,eval_X,eval_one,zero_pow (by decide : 2 ≠ 0),zero_add,C_1] at h
  apply mul_left_cancel₀ (X_ne_zero : (X : ℚ[X]) ≠ 0)
  rw [← sq]
  exact add_left_cancel (h.trans (add_comm _ _))

end RPH.Specialization
