module

public import RPH.TraceScalar
public import Mathlib.Analysis.Polynomial.MahlerMeasure

@[expose] public section


/-! Heights of monic factors over the rationals. The archimedean bound is
Mignotte's coefficient estimate. Scaling the roots by one common denominator
gives a direct, deliberately coarse, finite-place bound. -/
noncomputable section
open Polynomial Height
open scoped Classical
namespace RPH.Factor
variable {f g : ℚ[X]} {N : ℕ} {u : ℝ}

theorem denominator (hf : f.natDegree ≤ N)
    (hc : ∀ i, logHeight₁ (f.coeff i) ≤ u) :
    ∃ n : ℕ, n ≠ 0 ∧ (n : ℝ) ≤ Real.exp ((N+1 : ℝ)*u) ∧
      ∀ i, IsIntegral ℤ ((n : ℚ) * f.coeff i) := by
  choose a ha hb hi using fun i => NumberField.exists_nat_le_mulHeight₁ (f.coeff i)
  let S := Finset.range (N+1)
  refine ⟨∏ i ∈ S, a i,Finset.prod_ne_zero_iff.mpr (fun i _ => ha i),?_,?_⟩
  · rw [Nat.cast_prod]
    calc
      _ ≤ ∏ _i ∈ S, Real.exp u := Finset.prod_le_prod₀ (fun _ _ => by positivity)
        (fun i _ => (hb i).trans (by
          apply (Real.log_le_iff_le_exp (by positivity)).mp; exact hc i))
      _ = _ := by rw [Finset.prod_const,Finset.card_range,← Real.exp_nat_mul,Nat.cast_add_one]
  intro i
  by_cases hi' : i ∈ S
  · obtain ⟨b,hb'⟩ := Finset.dvd_prod_of_mem a hi'
    rw [hb',Nat.cast_mul,mul_comm (a i : ℚ),mul_assoc]
    exact (isIntegral_natCast (R := ℤ) b).mul (hi i)
  simp only [S,Finset.mem_range] at hi'
  rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i),mul_zero]
  exact isIntegral_zero

theorem cleared (hm : f.Monic) {n : ℕ} (hi : ∀ i, IsIntegral ℤ ((n : ℚ) * f.coeff i)) :
    ∃ p : ℤ[X], p.Monic ∧ p.map (algebraMap ℤ ℚ) = f.scaleRoots (n:ℚ) := by
  have h : f.scaleRoots (n:ℚ) ∈ lifts (algebraMap ℤ ℚ) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [coeff_scaleRoots]
    apply IsIntegrallyClosed.isIntegral_iff.mp
    rcases lt_trichotomy i f.natDegree with lt|rfl|gt
    · obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show f.natDegree - i ≠ 0 by omega)
      rw [hj,pow_succ,mul_comm,mul_assoc]
      exact ((isIntegral_natCast (R := ℤ) n).pow _).mul (hi i)
    · simp [hm.coeff_natDegree,isIntegral_one]
    · simp [coeff_eq_zero_of_natDegree_lt gt,isIntegral_zero]
  obtain ⟨p,hp⟩ := (mem_lifts _).mp h
  exact ⟨p,monic_of_injective (IsFractionRing.injective ℤ ℚ)
    (hp.symm ▸ (monic_scaleRoots_iff _).mpr hm),hp⟩

theorem divisor_integral (hm : f.Monic) (hg : g.Monic) (hd : g ∣ f)
    {n : ℕ} (hi : ∀ i, IsIntegral ℤ ((n : ℚ) * f.coeff i)) (i : ℕ) :
    IsIntegral ℤ ((n : ℚ)^(g.natDegree-i) * g.coeff i) := by
  obtain ⟨p,hp,he⟩ := cleared hm hi
  have hd' : g.scaleRoots (n:ℚ) ∣ p.map (algebraMap ℤ ℚ) := by
    rw [he]
    obtain ⟨q,rfl⟩ := hd
    refine ⟨q.scaleRoots (n:ℚ),?_⟩
    simpa only [natDegree_mul hg.ne_zero (right_ne_zero_of_mul hm.ne_zero),
      Nat.sub_self,pow_zero,one_smul] using mul_scaleRoots g q (n:ℚ)
  obtain ⟨q,hq⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hp hd'
  rw [((monic_scaleRoots_iff _).mpr hg).leadingCoeff,map_one,mul_one] at hq
  rw [mul_comm,← coeff_scaleRoots,← hq,coeff_map]
  exact isIntegral_algebraMap

theorem arch (hm : f.Monic) (hg : g.Monic) (hd : g ∣ f)
    (hf : f.natDegree ≤ N) (hc : ∀ i, logHeight₁ (f.coeff i) ≤ u) (i : ℕ) :
    ‖(g.coeff i : ℂ)‖ ≤ 2^N * (N+1 : ℝ) * Real.exp u := by
  let σ : ℚ →ₐ[ℚ] ℂ := Algebra.ofId _ _
  have hfg := (natDegree_le_of_dvd hd hm.ne_zero).trans hf
  have hS : (f.map σ.toRingHom).support ⊆ Finset.range (N+1) := by
    intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_natDegree_of_ne_zero
      (mem_support_iff.mp hj)).trans (natDegree_map_le.trans hf)))
  have hm' : (f.map σ.toRingHom).mahlerMeasure ≤ (N+1 : ℝ) * Real.exp u := by
    apply (mahlerMeasure_le_sum_norm_coeff _).trans
    rw [Polynomial.sum_def]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => norm_nonneg _)).trans ?_
    calc
      _ ≤ ∑ _ ∈ Finset.range (N+1), Real.exp u := Finset.sum_le_sum fun j _ => by
        rw [coeff_map]
        exact (Trace.embedding_bound σ _).trans (Real.exp_le_exp.mpr (hc j))
      _ = _ := by simp
  obtain ⟨q,rfl⟩ := hd
  have hq := (Monic.of_mul_monic_left hg hm).map σ.toRingHom
  have hb := norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure i
    (g.map σ.toRingHom) (q.map σ.toRingHom)
    (one_le_mahlerMeasure_of_one_le_norm_leadingCoeff (by rw [hq.leadingCoeff,norm_one]))
  rw [coeff_map,← Polynomial.map_mul] at hb
  rw [mul_assoc]
  refine hb.trans (mul_le_mul ?_ hm' (mahlerMeasure_nonneg _) (by positivity))
  exact_mod_cast (Nat.choose_le_two_pow _ _).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (natDegree_map_le.trans hfg))

theorem factor_height (N : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (f g : ℚ[X]) (u : ℝ), f.Monic → g.Monic → g ∣ f →
      f.natDegree ≤ N → 0 ≤ u → (∀ i, logHeight₁ (f.coeff i) ≤ u) →
      ∀ i, logHeight₁ (g.coeff i) ≤ A * (u+1) := by
  let C := 2^N * (N+1 : ℝ)
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (le_add_of_nonneg_left (by positivity))
  let B := (N:ℝ) * (N+1:ℝ)
  have hB : 0 ≤ B := by unfold B; positivity
  have hl := Real.log_nonneg hC
  refine ⟨3 * (Real.log C + B + 1),by linarith,?_⟩
  intro f g u hm hg hd hf hu hc i
  obtain ⟨n,hn,hn',hi⟩ := denominator hf hc
  have h : g.natDegree - i ≤ N := (Nat.sub_le _ _).trans
    ((natDegree_le_of_dvd hd hm.ne_zero).trans hf)
  rw [mul_assoc]
  apply Trace.rational_height _ (by positivity)
  refine ⟨?_,n^(g.natDegree-i),pow_ne_zero _ hn,?_,?_⟩
  · refine (arch hm hg hd hf hc i).trans ?_
    change C * Real.exp u ≤ _
    conv_lhs => lhs; rw [← Real.exp_log (by linarith : 0 < C)]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hl hu,mul_nonneg hB hu])
  · rw [Nat.cast_pow]
    refine (pow_le_pow_left₀ (by positivity) hn' _).trans ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)).trans ?_
    rw [← mul_assoc]
    change B * u ≤ _
    nlinarith [mul_nonneg hl hu]
  · have hv := (divisor_integral hm hg hd hi i).map (Algebra.ofId ℚ ℂ)
    simpa only [map_mul,map_pow,map_natCast,Algebra.ofId_apply,eq_ratCast,Nat.cast_pow] using hv

end RPH.Factor
