module

public import RPH.FactorRational
public import RPH.FactorTemplate

@[expose] public section


/-! Transfer of nonvanishing to arbitrary coefficient fields of bounded
degree. The discriminant plays no role in this step. -/
noncomputable section
open Filter Polynomial
namespace RPH.Factor
variable {k : ℕ} {a : Fin k → ℝ}

theorem moving_bound (h : RationalNonzero a) (B D : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ m : ℕ in atTop,
    ∀ (z : Fin k → ℤ) (K : Type) [Field K] [NumberField K] (A : Params k K),
      Module.finrank ℚ K ≤ B → A.totalDegree ≤ D → A ≠ 0 →
      logError a m z + polyHeight (C A) ≤ η*m →
        MvPolynomial.eval (fun i => (z i : K)) A ≠ 0 := by
  obtain ⟨D',hD',H,hH,ht⟩ := norm_bounds k B D
  obtain ⟨η,hη,hN⟩ := h D' hD'
  have hH' : 0 < H := by linarith
  refine ⟨η/2/H,by positivity,?_⟩
  filter_upwards [hN,eventual_linear_bound H (half_pos hη)] with m hm hlarge
  intro z K fld num A hb hd ha hc hz
  obtain ⟨Q,hq,hd',hh,hh'⟩ := ht K A hb hd ha
  apply hm z Q hd' hq _ (hh' z hz)
  have hu := mul_le_mul_of_nonneg_left hc hH'.le
  rw [← mul_assoc,mul_div_cancel₀ _ hH'.ne'] at hu
  have he := mul_le_mul_of_nonneg_right hH (logError_nonneg a m z)
  linarith

theorem moving_nonzero (h : RationalNonzero a) : MovingNonzero a := by
  intro B D _ _
  obtain ⟨η,hη,hN⟩ := moving_bound h B D
  refine ⟨η,hη,?_⟩
  filter_upwards [hN] with m hm
  intro z K fld num A hb hd ha hc
  exact hm z K A hb hd ha ((le_add_of_nonneg_right (logDisc_nonneg K)).trans hc)

end RPH.Factor
