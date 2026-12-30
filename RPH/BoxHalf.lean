module

public import RPH.BoxHalfAsymptotic
public import RPH.BoxRatio

@[expose] public section


/-! The corrected counts in §6.2, without assuming containment of corrected indices. -/
noncomputable section
open RPH.Laurent RPH.Box Filter Asymptotics
open scoped Topology
namespace RPH.BoxHalf
variable {s l L B : ℕ}

theorem correction_bound (c : Face s → ℤ) (hs : 0 < s) (hL : 0 < L)
    (hB : width c ≤ B) (l : ℕ) :
    (region s l L B).card ≤ (corrected l L B c).card + s*(2*width c)*(2*B+1)^(s+l-1) :=
  (strip hs hL l B (width c)).trans
    (Nat.add_le_add_right (Finset.card_le_card (inner c hs hL hB)) _)

theorem corrected_bounds (c : Face s → ℤ) (hs : 0 < s) (hL : 0 < L)
    {μ : Exponent s l} (hμ : ∀ i, forms L i μ ≤ c i) (hB : width c ≤ B) :
    (region s l L (B-width c)).card ≤ (corrected l L B c).card ∧
    (corrected l L B c).card ≤ (region s l L B).card :=
  ⟨Finset.card_le_card (inner c hs hL hB), fit_card c hs hL hμ B⟩

theorem corrected_error (c : Face s → ℤ) (hs : 0 < s) (hL : 0 < L)
    {μ : Exponent s l} (hμ : ∀ i, forms L i μ ≤ c i) :
    (fun B : ℕ => ((region s l L B).card : ℝ) - (corrected l L B c).card)
      =O[atTop] (fun B => (B : ℝ)^(s+l-1)) := by
  apply error_bound (d := fun B => (region s l L B).card)
    (t := fun B => (corrected l L B c).card) (s*(2*width c)) (s+l-1)
  filter_upwards [eventually_ge_atTop (width c)] with B hB
  exact ⟨fit_card c hs hL hμ B, correction_bound c hs hL hB l⟩

theorem ratio (c : Face s → ℤ) (hs : 0 < s) (hL : 0 < L)
    {μ : Exponent s l} (hμ : ∀ i, forms L i μ ≤ c i) :
    Tendsto (fun B => ((corrected l L B c).card : ℝ) / (region s l L B).card) atTop (𝓝 1) := by
  apply limit_one (s*(2*width c)*3^(s+l-1)*(2*(L*l+1))^l)
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (width c)] with B hB hb
  have hd := count_lower s l L B
  refine ⟨?_,fit_card c hs hL hμ B,
    factor_bound (by omega) hB (correction_bound c hs hL hb l) hd⟩
  by_contra! he
  rw [Nat.eq_zero_of_le_zero he,mul_zero] at hd
  exact (pow_pos hB (s+l)).not_ge hd

end RPH.BoxHalf
