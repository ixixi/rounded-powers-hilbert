module

public import RPH.EdgeInfinite
public import Mathlib.Algebra.QuadraticDiscriminant

@[expose] public section


/-! The discriminants at the repeated limiting root. -/
noncomputable section
namespace RPH.Joint

theorem repeated {m : ℕ} (hm : 0 < m) :
    let q := ((3:ℝ)/2)^m
    let b := (↑⌊-(2*q)⌋ : ℝ)
    let b' := -2 * (⌊q⌋ : ℝ)
    let c := (↑⌊q^2⌋ : ℝ)
    |b + 2*q| < 1 ∧ |b' + 2*q| < 2 ∧ |c - q^2| < 1 ∧
    0 < 4*(q^2 - c) ∧ 4*(q^2 - c) ≤ discrim 1 b c ∧ discrim 1 b' c ≤ 0 := by
  let q := ((3:ℝ)/2)^m
  have hq : 0 < q := by unfold q; positivity
  have h₁ := Int.floor_le (-(2*q))
  have h₂ := Int.lt_floor_add_one (-(2*q))
  have h₃ := Int.floor_le q
  have h₄ := Int.lt_floor_add_one q
  have h₅ := Int.floor_le (q^2)
  have h₆ := Int.lt_floor_add_one (q^2)
  have h₇ : (⌊q^2⌋:ℝ) < q^2 := by
    refine lt_of_le_of_ne h₅ fun h => ?_
    apply Edge.three_halves.1 (m*2) (by omega)
    rw [pow_mul,show ((3:ℝ)/2)^m = q from rfl,← h]
    simpa using (isIntegral_intCast (R := ℤ) (B := ℝ) ⌊q^2⌋)
  have h₈ : (⌊q⌋ : ℝ)^2 ≤ ⌊q^2⌋ := by
    rw [← Int.cast_pow]
    exact_mod_cast (Int.le_floor.mpr (by
      rw [Int.cast_pow]
      exact pow_le_pow_left₀ (by exact_mod_cast Int.floor_nonneg.mpr hq.le) h₃ 2) :
      ⌊q⌋ ^ 2 ≤ ⌊q^2⌋)
  dsimp only [discrim]
  dsimp only [q] at *
  refine ⟨abs_lt.mpr ⟨by linarith,by linarith⟩,?_,?_,?_,?_,?_⟩
  · exact abs_lt.mpr ⟨by linarith,by linarith⟩
  · exact abs_lt.mpr ⟨by linarith,by linarith⟩
  · linarith
  · nlinarith
  · linarith

end RPH.Joint
