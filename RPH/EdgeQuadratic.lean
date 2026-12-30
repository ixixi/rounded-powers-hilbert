module

public import RPH.EdgeBase
public import RPH.EdgeInfinite

@[expose] public section


/-! The first exceptional powers for the three quadratic examples. -/
noncomputable section
open Polynomial
open scoped Classical
namespace RPH.Edge

theorem sqrt_two : Threshold (Real.sqrt 2) 2 1 := by
  have ha : 1 < Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hsq := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hi : IsIntegral ℤ (Real.sqrt 2) := IsIntegral.of_pow (show 0 < 2 by decide)
    (by rw [hsq]; simpa using (isIntegral_natCast (R := ℤ) (B := ℝ) 2))
  refine ⟨ha,(hi.tower_top (A := ℚ)).isAlgebraic,?_⟩
  intro K _ _ _ s x he
  have h : x^2 = (2:ℤ) := by
    apply s.injective
    change s (x^2) = s (↑(2:ℤ):K)
    rw [lift_pow he,hsq,map_intCast]
    norm_num
  have hx := lift_norm he ha
  have hx2 : 1 < ‖s (x^2)‖ := by rw [map_pow,norm_pow]; exact one_lt_pow₀ hx (by decide)
  refine ⟨⟨⟨by decide,(lift_integral he |>.mpr hi).pow _,?_⟩,?_⟩,integer_rank hx2 2 h⟩
  · intro σ hne
    exact (hne (by rw [h,map_intCast])).elim
  · intro n hn
    by_contra! hh
    have hn' := hn.1
    have h1 : n = 1 := by omega
    subst n
    have hs : Small s x := by simpa [Small] using hn.2.2
    have hd := power_degree hx hs (show 0 < 2 by decide)
    rw [h,degree_one_of_integer,lift_minpoly he] at hd
    obtain ⟨r,hr⟩ := minpoly.natDegree_eq_one_iff.mp hd.symm
    exact irrational_sqrt_two.ne_rat r (by simpa using hr.symm)

theorem golden_unit : IsIntegral ℤ Real.goldenRatio⁻¹ := by
  rw [show Real.goldenRatio⁻¹ = Real.goldenRatio - 1 by
    rw [Real.inv_goldenRatio,← Real.one_sub_goldenConj]; ring]
  exact golden_data.1.sub isIntegral_one

theorem golden : Threshold Real.goldenRatio 1 1 := by
  obtain ⟨hi,-,hd,-⟩ := golden_data
  refine ⟨Real.one_lt_goldenRatio,(hi.tower_top (A := ℚ)).isAlgebraic,?_⟩
  intro K _ _ _ s x he
  have hu := (lift_integral (show s x⁻¹ = (↑(Real.goldenRatio⁻¹):ℂ) by
    rw [map_inv₀,he,Complex.ofReal_inv])).mpr golden_unit
  have hi' := (lift_integral he).mpr hi
  obtain ⟨hs,-,hr⟩ := quadratic_rank (lift_norm he Real.one_lt_goldenRatio)
    hi' hu (by rw [lift_minpoly he,hd])
  refine ⟨⟨?_,fun n hn => hn.1⟩,by rw [pow_one,hr]⟩
  exact ⟨by decide,hi'.pow _,by simpa only [pow_one,Small] using hs⟩

theorem sqrt_three_nonunit : ¬ IsIntegral ℤ (1+Real.sqrt 3)⁻¹ := by
  intro hi
  have he : ((1+Real.sqrt 3)⁻¹)^2 + (1+Real.sqrt 3)⁻¹ = (1:ℝ)/2 := by
    have hp : 0 < 1+Real.sqrt 3 := by positivity
    field_simp
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  apply rational_gap (1/2) 0 (by norm_num) (by norm_num)
  have hh := (hi.pow 2).add hi
  rw [he] at hh
  simpa using hh

theorem sqrt_three_conjugate {K : Type} [Field K] [NumberField K]
    {s : K →ₐ[ℚ] ℂ} {x : K} (he : s x = ↑(1+Real.sqrt 3 : ℝ))
    (σ : K ≃ₐ[ℚ] K) (hne : σ x ≠ x) :
    s (σ x) = ↑(1-Real.sqrt 3 : ℝ) ∧ ‖s (σ x)‖ < 1 := by
  have hsq := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have h : (x-1)^2 = 3 := by
    apply s.injective
    change s ((x-1)^2) = s 3
    rw [map_pow,map_sub,map_one,he,map_ofNat,Complex.ofReal_add,Complex.ofReal_one,
      add_sub_cancel_left,← Complex.ofReal_pow,hsq]
    norm_num
  have hh := congrArg σ h
  rw [map_pow,map_sub,map_one,map_ofNat,← h] at hh
  have hh' := (sq_eq_sq_iff_eq_or_eq_neg.mp hh).resolve_left
    (fun e => hne (sub_left_inj.mp e))
  have hσ : σ x = 1 + 1 - x := by linear_combination hh'
  have e : s (σ x) = ↑(1-Real.sqrt 3 : ℝ) := by
    rw [hσ,map_sub,map_add,map_one,he,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_one]
    ring
  refine ⟨e,?_⟩
  rw [e,Complex.norm_real,Real.norm_eq_abs,abs_lt]
  constructor <;> nlinarith [Real.sqrt_nonneg 3]

theorem sqrt_three : Threshold (1+Real.sqrt 3) 1 2 := by
  obtain ⟨hi,-,hd,-⟩ := sqrt_three_data
  have ha : 1 < 1+Real.sqrt 3 := by linarith [Real.sqrt_pos.mpr (show (0:ℝ) < 3 by norm_num)]
  refine ⟨ha,(hi.tower_top (A := ℚ)).isAlgebraic,?_⟩
  intro K _ _ _ s x he
  have hs : Small s x := fun σ h => (sqrt_three_conjugate he σ h).2.le
  have hc : ¬∃ σ : K ≃ₐ[ℚ] K, ‖s (σ x)‖ = 1 := by
    rintro ⟨σ,hσ⟩
    by_cases h : σ x = x
    · exact (lift_norm he ha).ne' (h ▸ hσ)
    · exact (sqrt_three_conjugate he σ h).2.ne hσ
  have hn : ¬ IsIntegral ℤ x⁻¹ := by
    rw [lift_integral (show s x⁻¹ = (↑((1+Real.sqrt 3)⁻¹):ℂ) by
      rw [map_inv₀,he,Complex.ofReal_inv])]
    exact sqrt_three_nonunit
  refine ⟨⟨?_,fun n hn => hn.1⟩,?_⟩
  · exact ⟨by decide,((lift_integral he).mpr hi).pow _,by simpa only [pow_one,Small] using hs⟩
  · simp only [pow_one,conjugateRank,ite_eq_right hc,ite_eq_right hn,lift_minpoly he,hd]

theorem quadratic_examples :
    Failure (Real.sqrt 2) 1 ∧ Failure Real.goldenRatio 1 ∧
      Success (1+Real.sqrt 3) 1 ∧ Failure (1+Real.sqrt 3) 2 :=
  ⟨sqrt_two.failure (by decide) le_rfl,golden.failure (by decide) le_rfl,sqrt_three.two⟩

end RPH.Edge
