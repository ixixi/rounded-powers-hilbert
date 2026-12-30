module

public import RPH.ModelHeightUniform
public import RPH.ModelHeightAuxiliaryFrame
public import RPH.ModelHeightFinish
public import RPH.LogComparison

@[expose] public section


/-! The logarithmic volume and the first auxiliary section realize
the same corrected Jacobian at every point. This removes the model
comparison from the hypotheses of the branch pole estimate. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.Projection RPH.Laurent RPH.LogForm RPH.DivisorOrder RPH.Series RPH.VojtaUse
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
variable {K : Type} [Field K] [NumberField K] {k : ℕ} {a : ℕ → Fin k → ℝ} (f : LocalFrame a K)

set_option maxHeartbeats 1200000 in
theorem log_comparison (setup : Setup) : LogComparison f := by
  intro c _ p l P E _ ρ _ Ω _ _ _ _ _ η V κ _ _ _ n u _ hV σ hσ L he hj
  have : IsScalarTower K E Ω := .of_algebraMap_eq' rfl
  have : IsScalarTower E (RingOf E f.s l) Ω := .of_algebraMap_eq' rfl
  obtain ⟨d,R,hr⟩ := log_frame hσ rfl setup u L hj
  obtain ⟨B,hB,b,S,hb,hs⟩ := Cover.square_frame u hσ setup hV
  have log := (setup.variety V.π).log V.sm
  have hH := (log.canonical V.D (log.snc V.D V.snc)).1
  have h : Cover.RealizesJ d b R S L := by
    intro y U W hu hw
    obtain ⟨A,δ,p,hA,hδ,hp,hj'⟩ := hj y
    obtain ⟨r,hr'⟩ := hr y U hu A δ hA hδ
    obtain ⟨s,hs'⟩ := hs y W hw p hp
    refine ⟨r*s,?_⟩
    rw [hr',hs',hj',he,map_mul]
    ring
  exact ⟨B,hB,d,b,R,S,hb,Cover.RealizesJ.regular d b R S h setup,
    Cover.uniform_bound d b R S setup hH hB hσ he h⟩

theorem branch_log_sections (setup : Setup) (h : BranchPurity) (hreg : RegularFactorial) :
    BranchLogSections f :=
  log_of_comparison f setup h hreg (log_comparison f setup)

theorem pole_bound_of_geometry (setup : Setup) (theoremA : Truncated)
    (h : BranchPurity) (hreg : RegularFactorial) : PoleBoundAt f :=
  pole_bound_of_comparison f setup theoremA h hreg (log_comparison f setup)

end RPH.ModelHeight
