module

public import RPH.CoeffCriterion
public import RPH.LocalResult

@[expose] public section


/-! Optimal bounds for visits after a bounded change of the centers. -/
noncomputable section
open RPH.Covers RPH.Series RPH.VojtaUse
namespace RPH.Coeff
variable {J k h : ℕ} {X : ℝ} {A : Fin J → Fin k → ℝ} {z : ℕ → Fin k → ℤ}
  {w : ℕ → Fin k → ℝ}

theorem capture_width (hX : 1 < X) (ha : IsAlgebraic ℚ X)
    (hA : ∀ j i, IsAlgebraic ℚ (A j i)) (hm : First X h)
    (hw : BoundedDiff w (center X A)) (C : ℝ) :
    ∃ T, GeometricThin ℚ T ∧ ∀ m, ¬ (independent A ∧ passes X A h (m % h)) →
      ∀ x, Visits.window w m C x → coords ℚ x ∈ T := by
  obtain ⟨K,_,_,f,_,hf⟩ := arithmetic hX ha hA
  obtain ⟨hd,he⟩ := hf h hm
  obtain ⟨B,hB⟩ := hw
  obtain ⟨T,ht,hT⟩ := Visits.all_windows f (C+B)
  refine ⟨T,ht,fun m hn x hx => hT m ?_ x ?_⟩
  · intro hg
    have h' := (he _ (Nat.mod_lt m f.pos)).mp hg
    rw [Nat.mod_mod_of_dvd m hd] at h'
    exact hn h'
  · intro i
    exact (abs_sub_le _ (w m i) _).trans (add_le_add (hx i) (hB m i))

theorem dependent_window (hX : 1 < X) (ha : IsAlgebraic ℚ X)
    (hA : ∀ j i, IsAlgebraic ℚ (A j i)) (hi : ¬ independent A)
    (hw : BoundedDiff w (center X A)) (C : ℝ) :
    ∃ T, GeometricThin ℚ T ∧ ∀ m x, Visits.window w m C x → coords ℚ x ∈ T := by
  obtain ⟨L,_,_,⟨D⟩⟩ := exists_data hX ha hA
  obtain ⟨T,ht,hT⟩ := Main.bounded_windows D.frame hw C
  exact ⟨T,ht,fun m => hT m (fun g => hi (D.needs_independence _ g))⟩

theorem dependent (hX : 1 < X) (ha : IsAlgebraic ℚ X)
    (hA : ∀ j i, IsAlgebraic ℚ (A j i)) (hi : ¬ independent A)
    (hz : BoundedRoundingAt (center X A) z) :
    (∃ T, GeometricThin ℚ T ∧ ∀ m, coords ℚ (z m) ∈ T) ∧ Visits.Maximum z 1 := by
  obtain ⟨L,_,_,⟨D⟩⟩ := exists_data hX ha hA
  obtain ⟨C,hC⟩ := hz
  obtain ⟨T,ht,hT⟩ := Visits.all_windows D.frame C
  have he (m) := hT m (fun g => hi (D.needs_independence _ g)) (z m) (hC m)
  exact ⟨⟨T,ht,he⟩,Visits.one ht he⟩

variable (hp : BranchPurity) (hc : Splitting.Comparison)
  (hs : OAI.NumberTheory.Vojta.Setup) (hv : Truncated) (hr : LogForm.RegularFactorial)
include hp hc hs hv hr

theorem no_exceptional (hX : 1 < X) (ha : IsAlgebraic ℚ X)
    (hA : ∀ j i, IsAlgebraic ℚ (A j i)) (hi : independent A)
    (hm : ∀ n, ¬ First X n) (hz : BoundedRoundingAt (center X A) z) :
    Visits.Maximum z 0 := by
  have hg : good X A := ⟨hi,fun n hn => (hm n hn).elim⟩
  exact Visits.zero ((criterion hp hc hs hv hr hX ha hA _ hz).1.mp hg)

theorem uniform_passes (hX : 1 < X) (ha : IsAlgebraic ℚ X)
    (hA : ∀ j i, IsAlgebraic ℚ (A j i)) (hm : First X h)
    (hw : BoundedDiff w (center X A)) :
    UniformOn w {m | independent A ∧ passes X A h (m%h)} := by
  obtain ⟨K,_,_,f,_,hf⟩ := arithmetic hX ha hA
  obtain ⟨hd,he⟩ := hf h hm
  apply hw.uniformOn_iff.mpr
  apply (Main.local_union hp hc hs hv hr f).of_subset
  intro m hg
  change f.GoodAt (m%f.M)
  rw [he _ (Nat.mod_lt m f.pos),Nat.mod_mod_of_dvd m hd]
  exact hg

end RPH.Coeff
