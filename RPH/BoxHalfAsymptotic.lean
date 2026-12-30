module

public import RPH.BoxHalfStrip

@[expose] public section


/-! The volume and fixed-width asymptotics with real-valued counts. -/
noncomputable section
open RPH.Box Filter Asymptotics
namespace RPH.BoxHalf
variable {s l L : ℕ}

theorem volume (s l L : ℕ) :
    (fun B : ℕ => ((region s l L B).card : ℝ)) =Θ[atTop] (fun B => (B : ℝ)^(s+l)) := by
  constructor
  · apply IsBigO.of_bound ((3 : ℝ)^(s+l))
    filter_upwards [eventually_gt_atTop 0] with B h
    have ht : (region s l L B).card ≤ 3^(s+l)*B^(s+l) := by
      rw [← mul_pow]
      exact (count_upper s l L B).trans (Nat.pow_le_pow_left (by omega) _)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact_mod_cast ht
  · apply IsBigO.of_bound (((2 * (L*l+1))^l : ℕ) : ℝ)
    filter_upwards with B
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast count_lower s l L B

theorem error_bound {d t : ℕ → ℕ} (C k : ℕ)
    (h : ∀ᶠ B in atTop, t B ≤ d B ∧ d B ≤ t B + C * (2*B+1)^k) :
    (fun B : ℕ => (d B : ℝ) - t B) =O[atTop] (fun B => (B : ℝ)^k) := by
  apply IsBigO.of_bound ((C : ℝ)*3^k)
  filter_upwards [h,eventually_gt_atTop 0] with B hb hB
  have ht : d B - t B ≤ C*3^k*B^k := by
    rw [mul_assoc, ← mul_pow]
    exact (Nat.sub_le_iff_le_add'.mpr hb.2).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  rw [← Nat.cast_sub hb.1, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (by positivity)]
  exact_mod_cast ht

theorem strip_error (hs : 0 < s) (hL : 0 < L) (l q : ℕ) :
    (fun B : ℕ => ((region s l L B).card : ℝ) - (region s l L (B-q)).card)
      =O[atTop] (fun B => (B : ℝ)^(s+l-1)) := by
  apply error_bound (d := fun B => (region s l L B).card)
    (t := fun B => (region s l L (B-q)).card) (s*(2*q)) (s+l-1)
  filter_upwards with B
  exact ⟨Finset.card_le_card (inner_subset hs hL l B q), strip hs hL l B q⟩

end RPH.BoxHalf
