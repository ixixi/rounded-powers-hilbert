module

public import RPH.RootObstruction
public import RPH.GenericDominance

@[expose] public section


/-! The arithmetic input to the geometric splitting problem. -/
noncomputable section
open RPH.Moving
namespace RPH.Series
variable {k : ℕ} {a : ℕ → Fin k → ℝ} {K : Type} [Field K] [NumberField K]

theorem captures (f : LocalFrame a K) (st : FixedST K) (hg : f.Good) : Captures f := by
  intro c hc m z hm he ι _ x hx
  obtain ⟨_,_,_,_,⟨P⟩⟩ := LocalProjection.frame_coordinates f c
  exact GenericDominance.small_parameters f st (hg c hc) P z hm he x hx

end RPH.Series
