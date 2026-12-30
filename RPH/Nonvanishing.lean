module

public import RPH.ResultantEstimate
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

@[expose] public section


/-! Over an integrally closed polynomial ring, a nonconstant polynomial of
degree at most D cannot be a (D+1)-st power in the fraction field. This
turns a zero into a root while retaining a uniform projective height bound. -/
noncomputable section
open Polynomial Filter
open scoped Classical
namespace RPH.Bounds
variable {k D : ℕ} {K : Type} [Field K]

theorem not_power (A : Params k K) (hA : A ≠ 0) (hd : A.totalDegree ≤ D)
    (z : Fin k → ℤ) (hz : MvPolynomial.eval (fun i => (z i : K)) A = 0)
    (y : Functions k K) : ¬ (generic (X^(D+1) - C A)).IsRoot y := by
  intro h
  rw [IsRoot.def,generic,Polynomial.map_sub,Polynomial.map_pow,map_X,map_C,eval_sub,
    eval_pow,eval_X,eval_C,sub_eq_zero] at h
  let : NormalizedGCDMonoid (Params k K) := Classical.arbitrary _
  obtain ⟨P,rfl⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := Params k K) (x := y) (Nat.succ_pos D) (by rw [h]; exact isIntegral_algebraMap)
  rw [← map_pow] at h
  have he := IsFractionRing.injective (Params k K) (Functions k K) h
  have hp : P ≠ 0 := by
    intro h0
    exact hA (by rw [← he,h0,zero_pow (Nat.succ_ne_zero _)])
  have ht : A.vars = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun i hi => ?_
    have hi' := MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi
    have hu := (A.degreeOf_le_totalDegree i).trans hd
    rw [← he,MvPolynomial.degreeOf_pow_eq i P _ hp] at hi' hu
    have hi'' : 1 ≤ P.degreeOf i := Nat.one_le_iff_ne_zero.mpr
      (right_ne_zero_of_mul hi')
    exact (Nat.not_succ_le_self D) ((Nat.le_mul_of_pos_right _ hi'').trans hu)
  have ht' := MvPolynomial.vars_eq_empty_iff_eq_C.mp ht
  rw [ht',MvPolynomial.eval_C] at hz
  exact hA (ht'.trans (by rw [hz,map_zero]))

theorem nonvanishing {a : Fin k → ℝ} (hr : RootExclusion a) : MovingNonzero a := by
  intro B D hB _
  let T : Unit → Template k (Index k) := fun _ => X^(D+1) - input k D
  obtain ⟨D',hD',H,hH,ht⟩ := uniform T
  obtain ⟨η,hη,hN⟩ := hr B D' hB hD'
  have hH' : 0 < H := by linarith
  refine ⟨η/2/H,by positivity,?_⟩
  filter_upwards [hN,eventual_linear_bound H (half_pos hη)] with m hm hlarge
  intro z K fld num A hb hd ha hc hz
  have hn : C A ≠ 0 := C_ne_zero.mpr ha
  have hp := inv_ne_zero (pivot_ne hn)
  let P : Params k K := (pivot (C A))⁻¹ • A
  have he : normalized (C A) = C P := smul_C _ _
  have hp' : P ≠ 0 := smul_ne_zero hp ha
  have hP : P.totalDegree ≤ D := by
    simpa only [P,MvPolynomial.totalDegree,MvPolynomial.support_smul_eq hp] using hd
  have hz' : MvPolynomial.eval (fun i => (z i : K)) P = 0 := by
    simp only [P,MvPolynomial.smul_eq_C_mul,map_mul,hz,mul_zero]
  have hi := apply_input (normalized (C A)) ((normalized_degree hn).trans_le
    ((degree_C A).trans_le hd))
  have h := ht K (C A) hn ()
  dsimp only [T,applyAt] at h
  unfold applyAt at hi
  rw [Polynomial.map_sub,Polynomial.map_pow,map_X,hi,he] at h
  have hs : (generic (X^(D+1) - C P)).Separable := by
    rw [generic,Polynomial.map_sub,Polynomial.map_pow,map_X,map_C]
    exact separable_X_pow_sub_C _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero D))
      (mt IsFractionRing.to_map_eq_zero_iff.mp hp')
  have hdeg : 1 ≤ (X^(D+1) - C P).natDegree := by rw [natDegree_X_pow_sub_C];omega
  apply hm z K _ ⟨hb,hdeg,natDegree_le_totalDegree _,h.1,hs⟩
    (monic_X_pow_sub_C P (Nat.succ_ne_zero _)) (not_power P hp' hP z hz') _ 0
  · rw [IsRoot.def,specialize,Polynomial.map_sub,Polynomial.map_pow,map_X,map_C,eval_sub,
      eval_pow,eval_X,eval_C,zero_pow (Nat.succ_ne_zero _),hz',sub_zero]
  have hu := mul_le_mul_of_nonneg_left hc hH'.le
  rw [← mul_assoc,mul_div_cancel₀ _ hH'.ne'] at hu
  have h₁ := mul_le_mul_of_nonneg_right hH (logDisc_nonneg K)
  have h₂ := mul_le_mul_of_nonneg_right hH (logError_nonneg a m z)
  unfold cost at *
  linarith [h.2]

end RPH.Bounds
