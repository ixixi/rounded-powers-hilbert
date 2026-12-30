module

public import RPH.HeightBigGlueCoordinates
public import RPH.ModelHeightLogInput

@[expose] public section


/-! The finite covering field admits a resolved model with a big
metrized line and integral generators. Additional functions may be
prescribed before resolution. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.Projection RPH.Laurent RPH.Series RPH.VojtaUse
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper

variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} (f : LocalFrame a K) (P : Split (f.W c) p l)
    [Algebra (RingOf E f.s l) Ω] [Algebra (TorusField E f.s l) Ω]
    [IsScalarTower (RingOf E f.s l) (TorusField E f.s l) Ω]
    [FiniteDimensional (TorusField E f.s l) Ω]

theorem exists_big_cover (setup : Setup) (ρ : K →+* E) (hρ : FiniteParameters ρ)
    (η : Ω) (W : Finset Ω) :
    ∃ V : Cover f P ρ η, V.extendsOn W ∧
      ∃ (H : V.X.Modules) (_ : IsLine H) (_ : Big V.π H) (d : Metric V.π H),
        IntegralGenerators V.i V.hi V.ι d (RingHom.id Ω) := by
  obtain ⟨A⟩ := RPH.ProjectiveLine.pencil
  obtain ⟨T,hT⟩ := field_generators (f := f) (l := l) (Ω := Ω) hρ
  obtain ⟨V,hV⟩ := cover_extra f P setup ρ hρ η (W ∪ T)
  refine ⟨V,fun w hw => hV w (Finset.mem_union_left T hw),V.big_model setup A T
    (fun t ht => hV t (Finset.mem_union_right W ht)) ?_⟩
  intro _
  rw [hT]
  exact ⟨fun x => isAlgebraic_algebraMap (⟨x,by simp⟩ : (⊤ : IntermediateField K Ω))⟩

theorem pole_bound_of_log_sections (setup : Setup) (theoremA : Truncated)
    (h : BranchLogSections f) : PoleBoundAt f := by
  obtain ⟨A⟩ := RPH.ProjectiveLine.pencil
  exact pole_bound_of_log f setup theoremA A h

end RPH.ModelHeight
