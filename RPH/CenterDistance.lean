module

public import RPH.CenterExclusion

@[expose] public section


/-! Exponential avoidance in the extended nonnegative reals. The empty
intersection has infimum infinity. -/
noncomputable section
open Filter
open scoped Classical ENNReal
namespace RPH.Covers
variable {k : ℕ} {K : Type} [Field K] {a : ℕ → Fin k → ℝ}

def distanceAt [NeZero k] (a : ℕ → Fin k → ℝ) (m : ℕ) (z : Fin k → ℤ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => |(z i : ℝ) - a m i|

theorem error_le_at [NeZero k] (a : ℕ → Fin k → ℝ) (m : ℕ) (z : Fin k → ℤ) :
    errorSizeAt a m z ≤ max 1 (distanceAt a m z) := by
  apply Finset.sup'_le
  rintro (_ | i) _
  · exact le_max_left _ _
  · exact le_trans (Finset.le_sup' (fun j => |(z j : ℝ) - a m j|) (Finset.mem_univ i))
      (le_max_right _ _)

theorem exponential_on {S : Set ℕ} [NumberField K] [NeZero k] (h : UniformOn a S)
    {T : Set (Fin k → K)} (ht : GeometricThin K T) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, m ∈ S →
      ENNReal.ofReal (Real.exp (c*m)) <
        ⨅ z : ↥(coords K ⁻¹' T), ENNReal.ofReal (distanceAt a m z.val) := by
  obtain ⟨c,hc,hN⟩ := h.exclusion (lattice ht)
  refine ⟨c/2,half_pos hc,?_⟩
  filter_upwards [hN,eventually_gt_atTop (0:ℕ)] with m hm hpos
  intro hS
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hpos
  apply lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos (c*m)) |>.mpr
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (half_lt_self hc) hm')))
  apply le_iInf
  intro z
  apply ENNReal.ofReal_le_ofReal
  have hz : c*m < logErrorAt a m z := lt_of_not_ge fun he => hm hS _ he z.property
  have he := (Real.lt_log_iff_exp_lt (zero_lt_one.trans_le (one_le_errorSizeAt a m z))).mp hz
  exact ((lt_max_iff.mp (he.trans_le (error_le_at a m z))).resolve_left
    (not_lt.mpr (Real.one_le_exp (by positivity)))).le

end RPH.Covers
