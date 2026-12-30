module

public import RPH.CoeffReduction
public import RPH.SparseMixed

@[expose] public section


/-! The single frame and all residue criteria attached to a coefficient array. -/
noncomputable section
open scoped Classical
open Module
namespace RPH.Coeff
variable {k J : ℕ} {X : ℝ} {A : Fin J → Fin k → ℝ}

theorem mixed : Mixed := fun N hn A B hd hf hr => Sparse.mixed N hn A B hd hf hr

theorem fixed : Fixed := fun N hn A hd hf hr => Sparse.fixed N hn A hd hf hr

theorem arithmetic_all (hX : 1 < X) (ha : IsAlgebraic ℚ X)
    (hA : ∀ j i, IsAlgebraic ℚ (A j i)) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (f : LocalFrame (center X A) L),
      (f.Good ↔ good X A) ∧ (∀ c, f.GoodAt c → independent A) ∧
      ∀ h, IsLeast {n : ℕ | 0 < n ∧ (Main.Pisot (X^n) ∨ Main.Salem (X^n))} h →
        h ∣ f.M ∧ ∀ c < f.M, f.GoodAt c ↔ independent A ∧
          finrank ℚ (space X A h (c % h)) < Main.threshold_rank (X^h) :=
by
  obtain ⟨L,_,_,⟨D⟩⟩ := exists_data hX ha hA
  exact ⟨L,inferInstance,inferInstance,D.frame,D.criterion mixed fixed,D.needs_independence,
    fun h hm => ⟨(D.first hm).2.2.1,fun c _ => D.residue mixed fixed hm c⟩⟩

theorem arithmetic (hX : 1 < X) (ha : IsAlgebraic ℚ X)
    (hA : ∀ j i, IsAlgebraic ℚ (A j i)) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (f : LocalFrame (center X A) L),
      (f.Good ↔ good X A) ∧
      ∀ h, IsLeast {n : ℕ | 0 < n ∧ (Main.Pisot (X^n) ∨ Main.Salem (X^n))} h →
        h ∣ f.M ∧ ∀ c < f.M, f.GoodAt c ↔ independent A ∧
          finrank ℚ (space X A h (c % h)) < Main.threshold_rank (X^h) :=
  reduction mixed fixed hX ha hA

end RPH.Coeff
