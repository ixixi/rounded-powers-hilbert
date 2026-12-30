module

public import RPH.Capture
public import RPH.Visits

@[expose] public section


/-! A single thin set captures the whole window, on every failed class. -/
noncomputable section
open scoped Classical
open Finset
namespace RPH.Visits
variable {k : ℕ} {K : Type} [Field K] [NumberField K] {a : ℕ → Fin k → ℝ}

theorem all_windows (f : LocalFrame a K) (C : ℝ) :
    ∃ T, Covers.GeometricThin ℚ T ∧ ∀ m, ¬ f.GoodAt (m % f.M) →
      ∀ x, window a m C x → Covers.coords ℚ x ∈ T := by
  have h (s : Finset ℕ) (hs : s ⊆ bad f.M f.GoodAt) :
      ∃ T, Covers.GeometricThin ℚ T ∧ ∀ m, m % f.M ∈ s →
        ∀ x, window a m C x → Covers.coords ℚ x ∈ T := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨_,Covers.extension (PolyThin.closed 1 one_ne_zero),by simp⟩
    | @insert i s _ ih =>
      have hi := mem_filter.mp (hs (mem_insert_self i s))
      obtain ⟨T,ht,he⟩ := capture f hi.2 C
      obtain ⟨S,hs',he'⟩ := ih (fun _ h => hs (mem_insert_of_mem h))
      refine ⟨_,ht.union hs',fun m hm x hx => ?_⟩
      exact (mem_insert.mp hm).imp (fun hi => he m hi x hx) (fun hv => he' m hv x hx)
  obtain ⟨T,ht,he⟩ := h _ (Finset.Subset.refl _)
  exact ⟨_,ht,fun m hm => he m (mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt m f.pos),hm⟩)⟩
end RPH.Visits
