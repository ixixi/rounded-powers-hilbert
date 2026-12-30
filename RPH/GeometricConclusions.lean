module

public import RPH.CoverExclusion
public import RPH.FreeClosureAll

@[expose] public section


/-! Specialization and threshold for the geometric definition, using
the three relative closedness tests and the height-one criterion. -/
noncomputable section
open RPH.Series RPH.Moving RPH.ClosedFibres
namespace RPH.Covers
variable {k : ℕ} {K : Type} [Field K] [NumberField K] {a : Fin k → ℝ}
    (f : Frame a K) {z : ℕ → Fin k → ℤ}

theorem failure (h : ¬f.Good) (hz : BoundedRounding a z) :
    ¬UH ℚ z ∧ ¬Uniform a ∧
    ∃ T, GeometricThin ℚ T ∧ {m | coords ℚ (z m) ∈ T}.Infinite := by
  obtain ⟨hn,hu,T,hT,hi⟩ := f.bounded_failure h hz
  exact ⟨mt uh_iff.mp hn, hu, _, extension hT,
    hi.mono (fun _ h => Set.mem_image_of_mem _ h)⟩

theorem tuple (st : FixedST K) (hp : Purity f.s) (hb : PoleBound f) (sp : EtaleSplits f.s)
    (hz : BoundedRounding a z) :
    (f.Good ↔ UH ℚ z) ∧ (UH ℚ z ↔ Uniform a) ∧ (Uniform a → AllUH z) := by
  rw [uh_iff,all_iff]
  exact f.tuple_of_covers st (Series.lift f st hp hb) sp hz

theorem full (st : FixedST K) (hp : Purity f.s) (hb : PoleBound f) (sp : EtaleSplits f.s)
    (ha : ∀ i, 1 < a i) (hinj : Function.Injective a) (hni : ∀ i, ¬ IsIntegral ℤ (a i)) :
    Uniform a ∧ ∀ u, BoundedRounding a u → AllUH u := by
  obtain ⟨hu,hh⟩ := f.full_of_covers st (Series.lift f st hp hb) sp ha hinj hni
  exact ⟨hu, fun _ hz => all_iff.mpr (hh _ hz)⟩

theorem threshold
    {X : ℝ} (hX : 1 < X) (ha : IsAlgebraic ℚ X) (hk : 0 < k) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (f : Frame (consecutive X k) L)
      (x : L), f.incl x = X ∧
      (0 < Rank.collapse f.incl x → 2 * Rank.collapse f.incl x ∣ f.M) ∧
      (FixedST L → Purity f.s → PoleBound f → EtaleSplits f.s →
        ∀ z, BoundedRounding (consecutive X k) z →
          (BelowThreshold f.incl x k ↔ UH ℚ z) ∧
          (UH ℚ z ↔ Uniform (consecutive X k)) ∧
          (Uniform (consecutive X k) → AllUH z)) := by
  obtain ⟨L,_,_,f,x,he,hd,h⟩ := Frame.threshold_of_covers FreeClosure.remaining hX ha hk
  refine ⟨L,inferInstance,inferInstance,f,x,he,hd,?_⟩
  intro st hp hb sp u hz
  rw [uh_iff,all_iff]
  exact h st (Series.lift f st hp hb) sp u hz

end RPH.Covers
