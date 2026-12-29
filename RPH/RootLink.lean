import RPH.RootObstruction
import RPH.GenericDominance

/-! The arithmetic input to the geometric splitting problem. -/
noncomputable section
open RPH.Moving
namespace RPH.Series
variable {k : ℕ} {a : Fin k → ℝ} {K : Type} [Field K] [NumberField K]

theorem captures (f : Frame a K) (st : FixedST K) (hg : f.Good) : Captures f := by
  intro c hc m z hm he ι _ x hx
  obtain ⟨_,_,_,_,⟨P⟩⟩ := Projection.frame_coordinates f c
  exact GenericDominance.small_parameters f st (hg c hc) P z hm he x hx

end RPH.Series
