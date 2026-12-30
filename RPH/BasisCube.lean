module

public import RPH.BasisDensity

@[expose] public section


/-! The real cube in the mixed embedding, measured in real and imaginary
coordinates for one embedding in each complex pair. -/
noncomputable section
open MeasureTheory MeasureTheory.Measure Module NumberField NumberField.mixedEmbedding
  NumberField.InfinitePlace Set Metric
open scoped Classical Pointwise NNReal ENNReal
namespace RPH.BasisVolume

def square (T : ℝ≥0) : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹' (ball (0 : ℝ) ((T : ℝ)/2) ×ˢ ball (0 : ℝ) ((T : ℝ)/2))

theorem square_measurable (T : ℝ≥0) : MeasurableSet (square T) :=
  Complex.measurableEquivRealProd.measurable (measurableSet_ball.prod measurableSet_ball)

theorem square_measure (T : ℝ≥0) : volume (square T) = (T : ℝ≥0∞)^2 := by
  rw [square,Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_ball.prod measurableSet_ball).nullMeasurableSet,
    volume_eq_prod,prod_prod,Real.volume_ball,show 2*((T : ℝ)/2) = T from by ring,
    ENNReal.ofReal_coe_nnreal,pow_two]

theorem square_norm {T : ℝ≥0} {z : ℂ} (hz : z ∈ square T) : ‖z‖ < (T : ℝ) := by
  have hr : z.re ∈ ball (0 : ℝ) ((T : ℝ)/2) := hz.1
  have hi : z.im ∈ ball (0 : ℝ) ((T : ℝ)/2) := hz.2
  rw [mem_ball_zero_iff,Real.norm_eq_abs] at hr hi
  linarith [Complex.norm_le_abs_re_add_abs_im z]

def cube (K : Type) [Field K] (T : ℝ≥0) : Set (mixedSpace K) :=
  (Set.univ.pi fun _ => ball (0 : ℝ) ((T : ℝ)/2)) ×ˢ (Set.univ.pi fun _ => square T)

theorem cube_measurable (K : Type) [Field K] [NumberField K] (T : ℝ≥0) :
    MeasurableSet (cube K T) :=
  (MeasurableSet.univ_pi fun _ => measurableSet_ball).prod
    (MeasurableSet.univ_pi fun _ => square_measurable T)

theorem cube_measure (K : Type) [Field K] [NumberField K] (T : ℝ≥0) :
    volume (cube K T) = (T : ℝ≥0∞)^(Module.finrank ℚ K) := by
  rw [cube,volume_eq_prod,prod_prod,volume_pi,volume_pi,pi_pi,pi_pi]
  simp_rw [Real.volume_ball,show 2*((T : ℝ)/2) = T from by ring,ENNReal.ofReal_coe_nnreal,
    square_measure,Finset.prod_const,Finset.card_univ]
  rw [← card_add_two_mul_card_eq_rank,pow_add,pow_mul]

theorem cube_norm {K : Type} [Field K] [NumberField K] {T : ℝ≥0} {z : mixedSpace K}
    (hz : z ∈ cube K T) : ‖z‖ < (T : ℝ) := by
  rw [norm_eq_sup'_normAtPlace,Finset.sup'_lt_iff]
  intro w _
  rcases w.isReal_or_isComplex with hw|hw
  · rw [normAtPlace_apply_of_isReal hw]
    have hh := mem_ball_zero_iff.mp (hz.1 ⟨w,hw⟩ (mem_univ _))
    exact hh.trans_le (half_le_self (NNReal.coe_nonneg T))
  · rw [normAtPlace_apply_of_isComplex hw]
    exact square_norm (hz.2 ⟨w,hw⟩ (mem_univ _))

end RPH.BasisVolume
