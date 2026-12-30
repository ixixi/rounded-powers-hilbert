module

public import RPH.SmallBasis
public import Mathlib.MeasureTheory.Group.Pointwise

@[expose] public section


/-! Averaging lattice translates over a fundamental region. -/
noncomputable section
open MeasureTheory Module Set
open scoped Classical Pointwise ENNReal
namespace RPH.BasisVolume
variable {E L : Type} [MeasurableSpace E] {μ : Measure E} {F s : Set E}
  [AddGroup L] [Countable L] [AddAction L E] [MeasurableConstVAdd L E]
  [VAddInvariantMeasure L E μ]

theorem many (fund : IsAddFundamentalDomain L F μ) (hS : MeasurableSet s)
    (M : ℝ≥0∞) (h : M * μ F < μ s) :
    ∃ (z : E) (I : Finset L), M < I.card ∧ ∀ i ∈ I, z ∈ i +ᵥ s := by
  by_contra h'
  apply h.not_ge
  rw [fund.measure_eq_tsum s, ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro I
  let t (i : L) : E → ℝ≥0∞ := (i +ᵥ s).indicator 1
  have hm (i : L) : MeasurableSet (i +ᵥ s) := hS.const_vadd i
  have hp (i : L) : μ ((i +ᵥ s) ∩ F) = ∫⁻ z, t i z ∂(μ.restrict F) := by
    rw [show t i = (i +ᵥ s).indicator 1 from rfl,lintegral_indicator_one (hm i),
      Measure.restrict_apply (hm i)]
  have he (z : E) : ∑ i ∈ I, t i z ≤ M := by
    let J := I.filter (fun i => z ∈ i +ᵥ s)
    have hJ : (J.card : ℝ≥0∞) ≤ M := le_of_not_gt fun hj =>
      h' ⟨z,J,hj,fun i hi => (Finset.mem_filter.mp hi).2⟩
    simpa only [J,Finset.sum_filter,t,
      Set.indicator_apply,Pi.one_apply] using
      (show ∑ _ ∈ J, (1 : ℝ≥0∞) ≤ M from by simpa using hJ)
  simp_rw [hp]
  rw [← lintegral_finsetSum _ (f := t)
    (fun i _ => measurable_one.indicator (hm i))]
  apply (lintegral_mono (g := fun _ => M) he).trans
  simp

theorem average (fund : IsAddFundamentalDomain L F μ) (hS : MeasurableSet s)
    (hp : 0 < μ s) (hs : μ s ≠ ⊤) (hF : μ F ≠ 0) (hf : μ F ≠ ⊤) :
    ∃ (z : E) (I : Finset L), μ s / μ F ≤ I.card ∧ ∀ i ∈ I, z ∈ i +ᵥ s := by
  obtain ⟨m,hm⟩ := ENNReal.exists_nat_gt (show μ s / μ F ≠ ⊤ from by
    rw [div_eq_mul_inv]; exact ENNReal.mul_ne_top hs (ENNReal.inv_ne_top.mpr hF))
  have hex : ∃ n : ℕ, μ s ≤ n * μ F := ⟨m,(ENNReal.div_le_iff hF hf).mp hm.le⟩
  let n := Nat.find hex
  have hn : μ s ≤ n * μ F := Nat.find_spec hex
  have hn' : n ≠ 0 := by
    intro h
    rw [h,Nat.cast_zero,zero_mul] at hn
    exact hp.not_ge hn
  obtain ⟨z,I,hI,hz⟩ := many fund hS ((n - 1 : ℕ) : ℝ≥0∞)
    (lt_of_not_ge (Nat.find_min hex (show n - 1 < n from by omega)))
  refine ⟨z,I,((ENNReal.div_le_iff hF hf).mpr hn).trans ?_,hz⟩
  apply Nat.cast_le.mpr
  have : n - 1 < I.card := Nat.cast_lt.mp hI
  omega

end RPH.BasisVolume
