module

public import RPH.CoeffCriterion
public import RPH.CoeffExample
public import RPH.CoeffAffine
public import RPH.DigitQuintic

@[expose] public section


/-! Specializing the coefficient criterion without any additional input. -/
noncomputable section
open RPH.Covers RPH.Series RPH.VojtaUse Filter Polynomial Module
namespace RPH
variable {k J h : ℕ} {X : ℝ}
  (hpur : BranchPurity) (hc : Splitting.Comparison) (hs : OAI.NumberTheory.Vojta.Setup)
  (hv : Truncated) (hr : LogForm.RegularFactorial)
include hpur hc hs hv hr

namespace Coeff

theorem nat_linear {b : ℕ} (hb : 1 < b) (α : Fin k → ℝ)
    (hα : ∀ i, IsAlgebraic ℚ (α i)) : conclusion (b:ℝ) (linear α) :=
  criterion hpur hc hs hv hr (by exact_mod_cast hb)
    (isIntegral_natCast b : IsIntegral ℚ (b:ℝ)).isAlgebraic (fun _ => hα)

theorem adjacent_criterion (hX : 1 < X) (ha : IsAlgebraic ℚ X) (k : ℕ) :
    conclusion X (adjacent X k) :=
  criterion hpur hc hs hv hr hX ha (fun _ i => ha.pow i.val)

theorem fractions_criterion {F : Type} [Field F] [Algebra F ℝ] [Algebra ℚ F]
    [IsScalarTower ℚ F ℝ] [Algebra.IsAlgebraic ℚ F]
    (hX : 1 < X) (ha : IsAlgebraic ℚ X) (s q : Fin k → Polynomial F)
    (hq : ∀ i, q i ≠ 0) (hp : ∀ i, (s i / q i).natDegree ≤ J)
    (w : ℕ → Fin k → ℝ)
    (hw : ∀ m i, aeval (X^m) (q i) ≠ 0 →
       w m i = aeval (X^m) (s i) / aeval (X^m) (q i))
    (z : ℕ → Fin k → ℤ) (hz : BoundedRoundingAt w z) :
    (good X (parts J (fun i => s i / q i)) ↔ UH ℚ z) ∧
      (UH ℚ z ↔ AllUH z) ∧ (AllUH z ↔ UniformAt w) :=
  fractions hX s q hq hp (criterion hpur hc hs hv hr hX ha (parts_alg J _)) w hw z hz

theorem rational_functions_criterion (hX : 1 < X) (ha : IsAlgebraic ℚ X) (s q : Fin k → Polynomial ℚ)
    (hq : ∀ i, q i ≠ 0) (hp : ∀ i, (s i / q i).natDegree ≤ J)
    (w : ℕ → Fin k → ℝ)
    (hw : ∀ m i, aeval (X^m) (q i) ≠ 0 →
       w m i = aeval (X^m) (s i) / aeval (X^m) (q i))
    (z : ℕ → Fin k → ℤ) (hz : BoundedRoundingAt w z) :
    (LinearIndependent ℚ (fun i : Option (Fin k) =>
       i.elim (1 : Polynomial ℚ) (fun j => s j / q j)) ∧ Main.below X k ↔ UH ℚ z) ∧
      (UH ℚ z ↔ AllUH z) ∧ (AllUH z ↔ UniformAt w) :=
  rational_functions hX s q hq hp (criterion hpur hc hs hv hr hX ha (parts_alg J _)) w hw z hz

theorem times_infinite_criterion (hX : 1 < X) (ha : IsAlgebraic ℚ X) (hn : ∀ h, ¬ First X h)
    (z : ℕ → Fin k → ℤ) (hz : BoundedRoundingAt (fun m (i : Fin k) => X^(m+i.val)) z) :
    (k ≤ (minpoly ℚ X).natDegree ↔ UH ℚ z) ∧
      (UH ℚ z ↔ AllUH z) ∧ (AllUH z ↔ UniformAt (fun m (i : Fin k) => X^(m+i.val))) :=
  times_infinite ha hn (adjacent_criterion hpur hc hs hv hr hX ha k) z hz

theorem times_finite_criterion (hX : 1 < X) (ha : IsAlgebraic ℚ X) (hm : First X h)
    (hk : 0 < k)
    (z : ℕ → Fin k → ℤ) (hz : BoundedRoundingAt (fun m (i : Fin k) => X^(m+i.val)) z) :
    (k ≤ h * (Main.threshold_rank (X^h) - 1) ↔ UH ℚ z) ∧
      (UH ℚ z ↔ AllUH z) ∧ (AllUH z ↔ UniformAt (fun m (i : Fin k) => X^(m+i.val))) :=
  times_finite hX ha hm hk (adjacent_criterion hpur hc hs hv hr hX ha k) z hz

theorem leading_digits_criterion {b : ℕ} (hb : 1 < b) (α : Fin k → ℝ) (ha : ∀ i, IsAlgebraic ℚ (α i))
    (z : ℕ → Fin k → ℤ) (hz : BoundedRoundingAt (fun m i => α i * (b:ℝ)^m) z) :
    (LinearIndependent ℚ (fun i : Option (Fin k) => i.elim (1:ℝ) α) ↔ UH ℚ z) ∧
      (UH ℚ z ↔ AllUH z) ∧ (AllUH z ↔ UniformAt (fun m i => α i * (b:ℝ)^m)) :=
  leading_digits hb α (nat_linear hpur hc hs hv hr hb α ha) z hz

theorem digits_exclusion_criterion {b : ℕ} (hb : 1 < b) {α : ℝ} (hi : Irrational α) (ha : IsAlgebraic ℚ α) (hα : 0 < α) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, ∀ s t : ℤ, s ≠ 0 →
      ⌊α * (b:ℝ)^m⌋ = s * t^2 → c*m < Real.log |(s:ℝ)|) ∧
    (∀ᶠ m : ℕ in atTop, ∀ y : ℤ, ∀ n : ℕ, 2 ≤ n → ⌊α * (b:ℝ)^m⌋ ≠ y^n) :=
  digits_exclusion hb hi hα (nat_linear hpur hc hs hv hr hb _ (fun _ => ha))

theorem affine_criterion (D : Fin k → Fin J) (B : Fin k → ℤ) (hX : 1 < X) (ha : IsAlgebraic ℚ X)
    (z : ℕ → Fin k → ℤ) (hz : BoundedRoundingAt (times X D B) z) :
    ((distinct X D B ∧ ∀ h, First X h → ∀ c < h,
      ∑ j, finrank ℚ (piece X D B h c j) < Main.threshold_rank (X^h)) ↔ UH ℚ z) ∧
      (UH ℚ z ↔ AllUH z) ∧ (AllUH z ↔ UniformAt (times X D B)) :=
  affine_times X D B (zero_lt_one.trans hX).ne'
    (criterion hpur hc hs hv hr hX ha (affine_alg X D B ha)) z hz

theorem quartic_frequency {z : ℕ → Fin 3 → ℤ}
    (hz : BoundedRoundingAt (fun m i => quarticBase^(m+i.val)) z) :
    Visits.Maximum z (1/2) := by
  rw [← adjacent_center quarticBase 3] at hz
  rw [← quarticBase_rate]
  exact frequency hpur hc hs hv hr quarticBase_large quarticBase_alg
    (fun _ i => quarticBase_alg.pow i.val) quarticBase_three quarticBase_first hz

end Coeff
namespace Digits
theorem decimal :
    ∀ᶠ m : ℕ in atTop,
      let P : ℚ[X] := Polynomial.X^5 + C (⌊(√2-1)*(10:ℝ)^m⌋ : ℚ) * Polynomial.X +
        C (⌊(√3-1)*(10:ℝ)^m⌋ : ℚ)
      P.natDegree = 5 ∧ P.Separable ∧ Groups.Full P := by
  apply decimal_quintic
  simpa using Coeff.nat_linear hpur hc hs hv hr (by decide : 1 < 10) decimals decimals_alg

end Digits
end RPH
