module

public import RPH.SimplePrimeQuadratic
public import RPH.SimplePrimeRadSqueeze

@[expose] public section


/-! Even for one coordinate below the threshold, the finite-place
correction can have linear size. -/
noncomputable section
open Filter Finset
open scoped Classical Topology
namespace RPH.SimplePrime.Quadratic

theorem two_valuation (m : ℕ) : m / 2 ≤ (value m).natAbs.factorization 2 := by
  apply (Nat.prime_two.pow_dvd_iff_le_factorization
    (Int.natAbs_ne_zero.mpr (value_positive m).ne')).mp
  apply Int.natCast_dvd_natCast.mp
  apply Int.dvd_natAbs.mpr
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using divisible m

theorem log_loss (m : ℕ) (hm : 2 ≤ m) :
    lograd (value m) + (((m/2:ℕ):ℝ)-1)*Real.log 2 ≤ Real.log |(value m:ℝ)| := by
  have hv := two_valuation m
  have hp : 2 ∈ (value m).natAbs.primeFactors :=
    Finsupp.mem_support_iff.mpr (by change (value m).natAbs.factorization 2 ≠ 0; omega)
  have hr := lograd_bound {2} (value m)
  simp only [Finset.sum_singleton,Nat.cast_ofNat,untruncated,Finset.sdiff_singleton_eq_erase] at hr
  rw [← untruncated_empty _ (value_positive m).ne',untruncated,sdiff_empty,← add_sum_erase _ _ hp]
  have h := mul_le_mul_of_nonneg_right
    (show ((m/2:ℕ):ℝ) ≤ (value m).natAbs.factorization 2 by exact_mod_cast hv)
    (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  rw [Nat.cast_ofNat]
  linarith

theorem linear_loss (L : ℤ → ℝ) (hL : ∀ b, L b ≤ lograd b) (m : ℕ) (hm : 6 ≤ m) :
    L (value m) + (m:ℝ) * (Real.log 2 / 4) ≤ Real.log |(value m:ℝ)| := by
  have hh : (m:ℝ) + 4 ≤ 4 * ((m/2:ℕ):ℝ) :=
    by exact_mod_cast (show m+4 ≤ 4*(m/2) by omega)
  linarith [hL (value m),log_loss m (by omega),
    mul_le_mul_of_nonneg_right hh (Real.log_pos (by norm_num : (1:ℝ) < 2)).le]

theorem not_sublinear (L : ℤ → ℝ) (hL : ∀ b, L b ≤ lograd b) :
    ¬ Sublinear id (fun m => L (value m) - Real.log |(value m:ℝ)|) := by
  intro h
  have hc := div_pos (Real.log_pos (by norm_num : (1:ℝ) < 2)) (by norm_num : (0:ℝ) < 4)
  obtain ⟨m,hm,hg⟩ := ((eventually_ge_atTop 6).and
    (h.eventually (lt_mem_nhds (neg_lt_zero.mpr hc)))).exists
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h' := (lt_div_iff₀ hp).mp
    (show -(Real.log 2 / 4) < (L (value m) - Real.log |(value m:ℝ)|) / (m:ℝ) from hg)
  linarith [linear_loss L hL m hm]

theorem correction_needed :
    Main.Pisot alpha ∧ ¬ IsIntegral ℤ alpha⁻¹ ∧ Main.threshold_rank alpha = 2 ∧
    Main.below alpha 1 ∧
    (∀ m, 0 < value m ∧ (value m:ℝ) = alpha^m + beta^m ∧ (2:ℤ)^(m/2) ∣ value m) ∧
    (¬ Sublinear id (fun m => logR1 (value m) - Real.log |(value m:ℝ)|)) ∧
    (¬ Sublinear id (fun m => logsf (value m) - Real.log |(value m:ℝ)|)) ∧
    ¬ Sublinear id (fun m => lograd (value m) - Real.log |(value m:ℝ)|) :=
  ⟨pisot,nonunit,rank,below,
    fun m => ⟨value_positive m,by rw [value_eq,trace_eq],divisible m⟩,
    not_sublinear _ (fun b => (logR1_le_logsf b).trans (logsf_le_lograd b)),
    not_sublinear _ logsf_le_lograd,not_sublinear _ (fun _ => le_rfl)⟩

end RPH.SimplePrime.Quadratic
