module

public import RPH.LocalFrame

@[expose] public section


/-! Linear logarithmic growth follows from each fixed local Laurent tuple. -/
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
namespace RPH
variable {k d : ℕ} {K : Type} [Field K] [NumberField K]

namespace LocalFrame
variable {a : ℕ → Fin k → ℝ} (f : LocalFrame a K)

theorem center_growth (c : ℕ) (j : Fin k) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ n : ℕ, Real.posLog (a (f.M*n+c) j) ≤ A + B*n := by
  let v := fun u => ‖f.incl (f.value u)‖
  let p := fun u => ‖f.incl (f.seed c (f.value u) j)‖
  refine ⟨Real.posLog f.support.card + ∑ u ∈ f.support, Real.posLog (p u),
    ∑ u ∈ f.support, Real.posLog (v u),add_nonneg Real.posLog_nonneg
      (Finset.sum_nonneg fun _ _ => Real.posLog_nonneg),
    Finset.sum_nonneg (fun _ _ => Real.posLog_nonneg),fun n => ?_⟩
  have h : |a (f.M*n+c) j| ≤ ∑ u ∈ f.support, v u ^ n * p u := by
    rw [← Real.norm_eq_abs,← Complex.norm_real,← f.lift,map_sum]
    refine (norm_sum_le ..).trans (Finset.sum_le_sum fun u _ => ?_)
    rw [map_mul,map_pow,norm_mul,norm_pow]
    exact le_rfl
  rw [← Real.posLog_abs]
  refine (Real.posLog_le_posLog (neg_one_lt_zero.le.trans (abs_nonneg _)) h).trans
    ((Real.posLog_sum _ _).trans ?_)
  rw [Real.log_of_nat_eq_posLog,add_assoc,Finset.sum_mul,← Finset.sum_add_distrib]
  refine add_le_add le_rfl (Finset.sum_le_sum fun u _ => ?_)
  apply Real.posLog_mul.trans
  rw [Real.posLog_pow,add_comm,mul_comm]

theorem integer_bound (c n : ℕ) (z : Fin k → ℤ) (j : Fin k) :
    Real.posLog (z j) ≤ Real.log 2 + logErrorAt a (f.M*n+c) z + Real.posLog (a (f.M*n+c) j) := by
  let m := f.M*n+c
  have he := Real.posLog_le_posLog (neg_one_lt_zero.le.trans (abs_nonneg _))
    (abs_le_errorSizeAt a m z j)
  rw [Real.posLog_eq_log ((one_le_errorSizeAt a m z).trans (le_abs_self _)),Real.posLog_abs] at he
  have he' := Real.posLog_add (x := (z j : ℝ) - a m j) (y := a m j)
  rw [sub_add_cancel] at he'
  exact he'.trans (add_le_add (add_le_add le_rfl he) le_rfl)

end LocalFrame
end RPH
