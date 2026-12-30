module

public import RPH.CaptureAll
public import RPH.LocalThreshold

@[expose] public section


/-! Transfer the complete criterion and the optimal rate along a bounded error. -/
noncomputable section
open RPH.Series RPH.VojtaUse RPH.Covers
namespace RPH.Main
variable {k : ℕ} {K : Type} [Field K] [NumberField K] {a w : ℕ → Fin k → ℝ}
    (f : LocalFrame a K)

theorem bounded_windows (hw : BoundedDiff w a) (C : ℝ) :
    ∃ T, GeometricThin ℚ T ∧ ∀ m, ¬ f.GoodAt (m % f.M) →
      ∀ x, Visits.window w m C x → coords ℚ x ∈ T := by
  obtain ⟨B,hB⟩ := hw
  obtain ⟨T,ht,hT⟩ := Visits.all_windows f (C+B)
  refine ⟨T,ht,fun m hn x hx => hT m hn x ?_⟩
  intro i
  exact (abs_sub_le _ (w m i) _).trans (add_le_add (hx i) (hB m i))

theorem bounded_result (hp : BranchPurity) (hc : Splitting.Comparison)
    (hs : OAI.NumberTheory.Vojta.Setup) (hv : Truncated) (hr : LogForm.RegularFactorial)
    (h : BoundedDiff w a) :
    (∀ c < f.M, f.GoodAt c ↔ UniformOn w {m | m % f.M = c}) ∧
    UniformOn w {m | f.GoodAt (m % f.M)} ∧
    (∀ C : ℝ, ∃ T, GeometricThin ℚ T ∧ ∀ m, ¬ f.GoodAt (m % f.M) →
      ∀ x, Visits.window w m C x → coords ℚ x ∈ T) ∧
    ∀ z, BoundedRoundingAt w z →
      (f.Good ↔ UH ℚ z) ∧ (UH ℚ z ↔ AllUH z) ∧ (AllUH z ↔ UniformAt w) ∧
        Visits.Maximum z (Visits.rate f.M f.GoodAt) := by
  refine ⟨fun _ i => (local_residue hp hc hs hv hr f i).trans h.uniformOn_iff.symm,
    h.uniformOn_iff.mpr (local_union hp hc hs hv hr f), bounded_windows f h, fun z hz => ?_⟩
  have hz' := h.boundedRoundingAt_iff.mp hz
  obtain ⟨he,hu,hg⟩ := local_tuple hp hc hs hv hr f hz'
  exact ⟨he,hu,hg.trans h.uniformAt_iff.symm,local_frequency hp hc hs hv hr f hz'⟩
end RPH.Main
