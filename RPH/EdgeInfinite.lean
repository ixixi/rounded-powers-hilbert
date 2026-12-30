module

public import RPH.EdgeField
public import RPH.EdgeResult

@[expose] public section


/-! No exceptional powers for the two nonintegral bases. -/
noncomputable section
namespace RPH.Edge

theorem rational_gap (q : ℚ) (b : ℤ) (hl : (b:ℚ) < q) (hr : q < (b:ℚ)+1) :
    ¬ IsIntegral ℤ (q:ℝ) := by
  intro h
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_ratCast_iff.mp h)
  change (z:ℚ) = q at hz
  rw [← hz] at hl hr
  have h₁ : b < z := by exact_mod_cast hl
  have h₂ : z < b+1 := by exact_mod_cast hr
  omega

theorem unbounded {a : ℝ} (ha : 1 < a) (halg : IsAlgebraic ℚ a) (hni : ¬ IsIntegral ℤ a) :
    (∀ n : ℕ, 0 < n → ¬IsIntegral ℤ (a^n)) ∧ ∀ k, 0 < k → Success a k := by
  refine ⟨fun n hn hi => hni (IsIntegral.of_pow hn hi),fun k hk => ?_⟩
  apply success ha halg hk
  intro K _ _ _ s x he n h
  exact (hni ((lift_integral he).mp (IsIntegral.of_pow h.1.1 h.1.2.1))).elim

theorem three_halves :
    (∀ n : ℕ, 0 < n → ¬ IsIntegral ℤ (((3:ℝ)/2)^n)) ∧
      ∀ k, 0 < k → Success (3/2) k := by
  apply unbounded (by norm_num)
  · simpa using (isAlgebraic_ratCast ℚ (A := ℝ) (3/2))
  · simpa using (rational_gap (3/2) 1 (by norm_num) (by norm_num))

def cubeRoot : ℝ := ((7:ℝ)/5)^((1:ℝ)/3)

theorem cubeRoot_cube : cubeRoot^3 = 7/5 := by
  unfold cubeRoot
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 7/5)]
  norm_num

theorem seven_fifths :
    1 < cubeRoot ∧ IsAlgebraic ℚ cubeRoot ∧
    (∀ n : ℕ, 0 < n → ¬IsIntegral ℤ (cubeRoot^n)) ∧ ∀ k, 0 < k → Success cubeRoot k := by
  have hx : 1 < cubeRoot := Real.one_lt_rpow (by norm_num) (by norm_num)
  have ha : IsAlgebraic ℚ cubeRoot := by
    apply IsAlgebraic.of_pow (show 0 < 3 by decide)
    rw [cubeRoot_cube]
    simpa using (isAlgebraic_ratCast ℚ (A := ℝ) (7/5))
  refine ⟨hx,ha,unbounded hx ha (fun h => ?_)⟩
  apply rational_gap (7/5) 1 (by norm_num) (by norm_num)
  simpa [cubeRoot_cube] using h.pow 3

end RPH.Edge
