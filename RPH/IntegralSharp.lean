module

public import RPH.IntegralObservation

@[expose] public section


/-! The Cauchy bound with a constant independent of the degree, using each
exponent once. The modulus at an infinite place precedes its multiplicity. -/
noncomputable section
open NumberField Height RPH.IntegralCost
open scoped Classical
namespace RPH.IntegralSharp

variable {K : Type} [Field K] {d : ℕ} {x : K} {a : Fin (d+1) → K}

theorem geometric {t M : ℝ} (hM : 1 ≤ M) (h : 2*M < t) (d : ℕ) :
    M * ∑ i ∈ Finset.range (d+1), t^i < t^(d+1) := by
  induction d with
  | zero => simp; linarith
  | succ d ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ t (d+1)]
    have ht : 0 < t := by linarith
    have h' := mul_lt_mul_of_pos_left (show 1+M < t by linarith) (pow_pos ht (d+1))
    linarith

theorem arch_bound (w : AbsoluteValue K ℝ)
    (he : x ^ (d+1) = ∑ i, a i * x ^ i.val)
    {M : ℝ} (hM : 1 ≤ M) (ha : ∀ i, w (a i) ≤ M) :
    w x ≤ 2 * M := by
  by_contra! h
  apply (geometric hM h d).not_ge
  rw [← Fin.sum_univ_eq_sum_range,Finset.mul_sum,← map_pow,he]
  refine (AbsoluteValue.sum_le _ _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_mul,map_pow]
  exact mul_le_mul_of_nonneg_right (ha i) (pow_nonneg (w.nonneg _) _)

theorem finite_bound (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    (he : x ^ (d+1) = ∑ i, a i * x ^ i.val)
    {M : ℝ} (hM : 1 ≤ M) (ha : ∀ i, w (a i) ≤ M) :
    w x ≤ M := by
  by_cases hx : w x ≤ 1
  · exact hx.trans hM
  have hx' : 1 < w x := lt_of_not_ge hx
  obtain ⟨i,_,h⟩ := hw.finset_image_add_of_nonempty
    (g := fun i => a i * x ^ i.val) Finset.univ_nonempty
  rw [← he,map_pow,pow_succ',map_mul,map_pow] at h
  refine le_of_mul_le_mul_right (h.trans ?_) (pow_pos (zero_lt_one.trans hx') d)
  exact mul_le_mul (ha i) (pow_le_pow_right₀ hx'.le (Nat.le_of_lt_succ i.isLt))
    (pow_nonneg (w.nonneg _) _) (zero_le_one.trans hM)

theorem arch (w : AbsoluteValue K ℝ) (he : x ^ (d+1) = ∑ i, a i * x ^ i.val) :
    Real.posLog (w x) ≤ Real.log 2 + ∑ i, Real.posLog (w (a i)) := by
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image Finset.univ (fun i => w (a i))
    Finset.univ_nonempty
  have hx := arch_bound w he (le_max_left 1 (w (a i))) (fun j =>
    (hmax j (Finset.mem_univ _)).trans (le_max_right _ _))
  refine (Real.posLog_le_posLog (by linarith [w.nonneg x]) hx).trans ?_
  have hM : 1 ≤ max 1 (w (a i)) := le_max_left _ _
  have hpos : 0 < max 1 (w (a i)) := zero_lt_one.trans_le hM
  have h2 : 1 ≤ 2 * max 1 (w (a i)) := by linarith
  rw [Real.posLog_eq_log (h2.trans (le_abs_self _)), Real.log_mul (by norm_num) hpos.ne']
  apply add_le_add_right
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => Real.posLog (w (a i)))
    (fun _ _ => Real.posLog_nonneg) hi)
  rcases le_total 1 (w (a i)) with h | h
  · rw [max_eq_right h, Real.posLog_eq_log (h.trans (le_abs_self _))]
  · rw [max_eq_left h, Real.log_one]
    exact Real.posLog_nonneg

variable [NumberField K]

theorem height_root 
    (he : x ^ (d+1) = ∑ i, a i * x ^ i.val) :
    logHeight₁ x ≤ (∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log 2) +
      ∑ i, logHeight₁ (a i) := by
  obtain ⟨T,_,hT,ha⟩ := family ∅ x a
  rw [global_on hT]
  simp_rw [fun i => global_on (ha i)]
  rw [Finset.sum_add_distrib,← add_assoc,Finset.sum_comm (s := Finset.univ)
      (t := (Finset.univ : Finset (InfinitePlace K))),Finset.sum_comm (s := Finset.univ) (t := T),
    ← Finset.sum_add_distrib]
  refine add_le_add (Finset.sum_le_sum (fun v _ => ?_)) (Finset.sum_le_sum fun v _ =>
    finite v.val (fun x y => v.add_le x y) (fun i => Nat.le_of_lt_succ i.isLt) he)
  rw [← Finset.mul_sum,← mul_add]
  exact mul_le_mul_of_nonneg_left (arch v.val he) (Nat.cast_nonneg _)

end RPH.IntegralSharp
