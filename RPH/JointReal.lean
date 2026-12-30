module

public import RPH.JointRealStable

@[expose] public section


/-! Uniform reality of the roots after rounding and constant shifts. -/
noncomputable section
open Polynomial RPH.Groups Filter Topology
namespace RPH.Joint

variable {d : ℕ} {x ε : ℝ}

/-- Dividing by the leading scale after substituting `X = q*t`. -/
theorem scaled_family (q : ℝ) (hq : 0 < q) (v : Fin d → ℤ) (t : ℝ) :
    aeval (q*t) (rationalFamily v) =
      q^d * (monicFamily (fun i : Fin d => (v i:ℝ)/q^(i.val+1))).eval t := by
  simp only [rationalFamily,monicFamily,map_add,map_sum,map_mul,map_pow,aeval_X,
    map_intCast,eval_add,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,
    mul_add,Finset.mul_sum,mul_pow]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have e : q^d = q^(d-(i.val+1)) * q^(i.val+1) := by
    rw [← pow_add,Nat.sub_add_cancel i.isLt]
  rw [e]
  field_simp

/-- Both errors are permitted at their simultaneous upper bounds. -/
theorem scaled_error (hx : 1 < x) (m : ℕ) (c v : Fin d → ℤ) (u : ℤ)
    (hv : ∀ i, |(v i:ℝ) - (c i:ℝ)*(x^m)^(i.val+1)| ≤ Real.exp (ε*m))
    (hu : |(u:ℝ)| ≤ Real.exp (ε*m)) (i : Fin d) :
    |(offset v u i:ℝ)/(x^m)^(i.val+1) - (c i:ℝ)| ≤ 2*(Real.exp ε / x)^m := by
  have hp : 0 < (x^m)^(i.val+1) := by positivity
  have hu' : |((if i.val+1=d then u else 0 : ℤ):ℝ)| ≤ Real.exp (ε*m) := by
    split_ifs
    · exact hu
    · simpa using (Real.exp_pos (ε*m)).le
  have hb : |(offset v u i:ℝ) - (c i:ℝ)*(x^m)^(i.val+1)| ≤ 2*Real.exp (ε*m) := by
    rw [offset,Int.cast_add,add_sub_right_comm,two_mul]
    exact (abs_add_le _ _).trans (add_le_add (hv i) hu')
  rw [div_sub' hp.ne',mul_comm _ (c i:ℝ),abs_div,abs_of_pos hp,div_pow,
    ← Real.exp_nat_mul,mul_comm (m:ℝ),← mul_div_assoc]
  exact div_le_div₀ (by positivity) hb (by positivity)
    (le_self_pow₀ (one_le_pow₀ hx.le) (Nat.succ_ne_zero i.val))

theorem scaled_bound_limit (hx : 1 < x) (hε : ε < Real.log x) :
    Tendsto (fun m : ℕ => 2*(Real.exp ε / x)^m) atTop (𝓝 0) := by
  have he : Real.exp ε / x < 1 := by
    rw [div_lt_one (by positivity : 0 < x)]
    exact (Real.exp_lt_exp.mpr hε).trans_eq (Real.exp_log (by positivity))
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) he).const_mul 2

/-- Coefficientwise convergence for any sequence of admissible perturbations. -/
theorem scaled_coeff_limit (hx : 1 < x) (hε : ε < Real.log x) (c : Fin d → ℤ)
    (v : ℕ → Fin d → ℤ) (u : ℕ → ℤ)
    (hv : ∀ᶠ m : ℕ in atTop, ∀ i, |(v m i:ℝ) - (c i:ℝ)*(x^m)^(i.val+1)| ≤ Real.exp (ε*m))
    (hu : ∀ᶠ m : ℕ in atTop, |(u m:ℝ)| ≤ Real.exp (ε*m)) (i : Fin d) :
    Tendsto (fun m => (offset (v m) (u m) i:ℝ)/(x^m)^(i.val+1)) atTop (𝓝 (c i:ℝ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (scaled_bound_limit hx hε)
  filter_upwards [hv,hu] with m hm hn
  rw [Real.norm_eq_abs]
  exact scaled_error hx m c _ _ hm hn i

/-- The same large-time cutoff works for every allowed approximation and shift. -/
theorem perturbed_real (hx : 1 < x) (hε : ε < Real.log x)
    (c : Fin d → ℤ) (hc : DistinctRealRoots c) :
    ∀ᶠ m : ℕ in atTop, ∀ (v : Fin d → ℤ) (u : ℤ),
      (∀ i, |(v i:ℝ) - (c i:ℝ)*(x^m)^(i.val+1)| ≤ Real.exp (ε*m)) →
      |(u:ℝ)| ≤ Real.exp (ε*m) → DistinctRealRoots (offset v u) := by
  obtain ⟨δ,hδ,hs⟩ := Metric.eventually_nhds_iff.mp (real_stability c hc)
  have ht := scaled_bound_limit hx hε
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with m hm
  intro v u hv hu
  let w : Fin d → ℝ := fun i => (offset v u i:ℝ)/(x^m)^(i.val+1)
  have hw : dist w (fun i => (c i:ℝ)) < δ := by
    refine (dist_pi_lt_iff hδ).mpr fun i => ?_
    rw [Real.dist_eq]
    exact (scaled_error hx m c v u hv hu i).trans_lt hm
  obtain ⟨t,hi,hr⟩ := hs hw
  refine ⟨fun i => x^m*t i, fun _ _ h => hi (mul_left_cancel₀
    (show x^m ≠ 0 by positivity) h),fun i => ?_⟩
  rw [scaled_family _ (by positivity),hr,mul_zero]

/-- The particular floors in the split family are among the allowed perturbations. -/
theorem splitCoeff_rounded_real (hx : 1 < x) (d : ℕ) :
    ∀ᶠ m : ℕ in atTop, DistinctRealRoots (rounded x (splitCoeff d) m) := by
  filter_upwards [perturbed_real hx (Real.log_pos hx) _ (splitCoeff_real d)] with m hm
  have h (i : Fin d) :
      |(rounded x (splitCoeff d) m i:ℝ) - (splitCoeff d i:ℝ)*(x^m)^(i.val+1)| ≤
        Real.exp (0*m) := by
    rw [rounded,← pow_mul,← pow_mul,mul_comm (i.val+1) m,zero_mul,Real.exp_zero,
      abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    exact le_of_lt (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _))
  have ho (v : Fin d → ℤ) : offset v 0 = v := by funext i; simp [offset]
  simpa only [ho] using hm _ 0 h (by simp)

end RPH.Joint
