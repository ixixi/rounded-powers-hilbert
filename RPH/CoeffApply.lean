module

public import RPH.CoeffAdjacent
public import RPH.CoeffFractions
public import RPH.DigitPowers
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section


/-! Applications of the criterion to rational functions, adjacent times and digits. -/
noncomputable section
open scoped Classical
open RPH.Covers Polynomial Filter
namespace RPH.Coeff
variable {k J h : ℕ} {X : ℝ} {F : Type} [Field F] [Algebra F ℝ]

def conclusion (X : ℝ) (A : Fin J → Fin k → ℝ) : Prop :=
  ∀ z : ℕ → Fin k → ℤ, BoundedRoundingAt (center X A) z →
    (good X A ↔ UH ℚ z) ∧ (UH ℚ z ↔ AllUH z) ∧ (AllUH z ↔ UniformAt (center X A))

theorem fractions (hX : 1 < X) (s q : Fin k → Polynomial F)
    (hq : ∀ i, q i ≠ 0) (hp : ∀ i, (s i / q i).natDegree ≤ J)
    (H : conclusion X (parts J (fun i => s i / q i)))
    (w : ℕ → Fin k → ℝ)
    (hw : ∀ m i, aeval (X^m) (q i) ≠ 0 →
       w m i = aeval (X^m) (s i) / aeval (X^m) (q i))
    (z : ℕ → Fin k → ℤ) (hz : BoundedRoundingAt w z) :
    (good X (parts J (fun i => s i / q i)) ↔ UH ℚ z) ∧
      (UH ℚ z ↔ AllUH z) ∧ (AllUH z ↔ UniformAt w) := by
  have he := bounded_fractions hX s q hq hp w hw
  rw [he.uniformAt_iff]
  exact H _ (he.boundedRoundingAt_iff.mp hz)

theorem rational_functions (hX : 1 < X) (s q : Fin k → Polynomial ℚ)
    (hq : ∀ i, q i ≠ 0) (hp : ∀ i, (s i / q i).natDegree ≤ J)
    (H : conclusion X (parts J (fun i => s i / q i)))
    (w : ℕ → Fin k → ℝ)
    (hw : ∀ m i, aeval (X^m) (q i) ≠ 0 →
       w m i = aeval (X^m) (s i) / aeval (X^m) (q i))
    (z : ℕ → Fin k → ℤ) (hz : BoundedRoundingAt w z) :
    (LinearIndependent ℚ (fun i : Option (Fin k) =>
       i.elim (1 : Polynomial ℚ) (fun j => s j / q j)) ∧ Main.below X k ↔ UH ℚ z) ∧
      (UH ℚ z ↔ AllUH z) ∧ (AllUH z ↔ UniformAt w) := by
  have he := fractions hX s q hq hp H w hw z hz
  rwa [parts_rat,rational_polynomial X _ hp] at he

theorem times_infinite (ha : IsAlgebraic ℚ X) (hn : ∀ h, ¬ First X h)
    (H : conclusion X (adjacent X k))
    (z : ℕ → Fin k → ℤ) (hz : BoundedRoundingAt (fun m (i : Fin k) => X^(m+i.val)) z) :
    (k ≤ (minpoly ℚ X).natDegree ↔ UH ℚ z) ∧
      (UH ℚ z ↔ AllUH z) ∧ (AllUH z ↔ UniformAt (fun m (i : Fin k) => X^(m+i.val))) := by
  rw [← adjacent_infinite ha hn,← adjacent_center X k]
  rw [← adjacent_center X k] at hz
  exact H _ hz

theorem times_finite (hX : 1 < X) (ha : IsAlgebraic ℚ X) (hm : First X h)
    (hk : 0 < k) (H : conclusion X (adjacent X k))
    (z : ℕ → Fin k → ℤ) (hz : BoundedRoundingAt (fun m (i : Fin k) => X^(m+i.val)) z) :
    (k ≤ h * (Main.threshold_rank (X^h) - 1) ↔ UH ℚ z) ∧
      (UH ℚ z ↔ AllUH z) ∧ (AllUH z ↔ UniformAt (fun m (i : Fin k) => X^(m+i.val))) := by
  rw [← adjacent_finite hX ha hm hk,← adjacent_center X k]
  rw [← adjacent_center X k] at hz
  exact H _ hz

theorem leading_digits {b : ℕ} (hb : 1 < b) (α : Fin k → ℝ)
    (H : conclusion (b:ℝ) (linear α))
    (z : ℕ → Fin k → ℤ) (hz : BoundedRoundingAt (fun m i => α i * (b:ℝ)^m) z) :
    (LinearIndependent ℚ (fun i : Option (Fin k) => i.elim (1:ℝ) α) ↔ UH ℚ z) ∧
      (UH ℚ z ↔ AllUH z) ∧ (AllUH z ↔ UniformAt (fun m i => α i * (b:ℝ)^m)) := by
  rw [← digits hb α,← linear_center (b:ℝ) α]
  rw [← linear_center (b:ℝ) α] at hz
  exact H _ hz

theorem irrational_independent {α : ℝ} (hi : Irrational α) :
    LinearIndependent ℚ (fun i : Option (Fin 1) => i.elim (1:ℝ) (fun _ => α)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg
  have he : (g none : ℝ) + (g (some 0) : ℝ)*α = 0 := by
    simpa [Fintype.sum_option,Algebra.smul_def] using hg
  have hn : g (some 0) = 0 := by
    by_contra hn
    apply hi
    refine ⟨(-g none)/(g (some 0)),?_⟩
    rw [Rat.cast_div,Rat.cast_neg,div_eq_iff (by exact_mod_cast hn : (g (some 0) : ℝ) ≠ 0)]
    linarith
  rintro (_|i)
  · simpa [hn] using he
  · rwa [Subsingleton.elim i 0]

theorem digits_exclusion {b : ℕ} (hb : 1 < b) {α : ℝ} (hi : Irrational α) (hα : 0 < α)
    (H : conclusion (b:ℝ) (linear (fun _ : Fin 1 => α))) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, ∀ s t : ℤ, s ≠ 0 →
      ⌊α * (b:ℝ)^m⌋ = s * t^2 → c*m < Real.log |(s:ℝ)|) ∧
    (∀ᶠ m : ℕ in atTop, ∀ y : ℤ, ∀ n : ℕ, 2 ≤ n → ⌊α * (b:ℝ)^m⌋ ≠ y^n) := by
  obtain ⟨h₁,h₂,h₃⟩ := leading_digits hb _ H _ (boundedRoundingAt_floor _)
  have U : UniformAt (Digits.w (b:ℝ) α) := h₃.mp (h₂.mp (h₁.mp (irrational_independent hi)))
  exact ⟨Digits.squarepart_growth U,Digits.no_perfect_powers (by exact_mod_cast hb) hα U⟩

end RPH.Coeff
