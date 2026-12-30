module

public import RPH.LogBranch

@[expose] public section


/-! Remaining inputs to the logarithmic argument. Smooth normality
is a general algebraic statement. The compatible frames and spreading
conditions are independent of the chosen branch and valuation. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.Projection RPH.ModelHeight RPH.Laurent RPH.Series RPH.VojtaUse
namespace RPH.LogForm
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper

variable {K : Type} [Field K] [NumberField K] {k : ℕ} {a : ℕ → Fin k → ℝ} (f : LocalFrame a K)

def SmoothNormal : Prop :=
  ∀ (k C : Type) [Field k] [CommRing C] [IsDomain C] (g : k →+* C),
    g.Smooth → IsIntegrallyClosed C

omit [NumberField K] in
theorem affine_normal (h : SmoothNormal) (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ sp K) [Smooth π] (U : X.Opens) (ha : IsAffineOpen U) (hU : Nonempty U) :
    IsIntegrallyClosed Γ(X,U) := by
  let e := (Scheme.ΓSpecIso (.of K)).inv
  have he : e.hom.Smooth := RingHom.Smooth.of_bijective (ConcreteCategory.bijective_of_isIso e)
  have hg := π.smooth_appLE (isAffineOpen_top _) ha (by simp)
  exact h K _ _ (he.comp hg)

def DifferentialModels : Prop :=
  ∀ (c : ℕ), c < f.M → ∀ (p l : ℕ) (P : Split (f.W c) p l)
    (E : Type) [Field E] (ρ : K →+* E), FiniteParameters ρ →
  ∀ (Ω : Type) [Field Ω] [Algebra (RingOf E f.s l) Ω] [Algebra (TorusField E f.s l) Ω]
    [IsScalarTower (RingOf E f.s l) (TorusField E f.s l) Ω]
    [FiniteDimensional (TorusField E f.s l) Ω] (η : Ω) (V : Cover f P ρ η),
    let κ := (algebraMap (RingOf E f.s l) Ω).comp (algebraMap E (RingOf E f.s l))
    let _ := ρ.toAlgebra
    let _ := κ.toAlgebra
    let _ := (κ.comp ρ).toAlgebra
    ∀ (α : Type) [Fintype α] (x : α → E), IntermediateField.adjoin K (Set.range x) = ⊤ →
      V.extendsOn (baseValues x Ω) →
      ∀ (B : BaseSections V x) (σ : V.X.functionField ≃+* Ω), Compatible V σ →
      ∃ F : ∀ y, LocalData V y, (∀ y, (F y).embed = fromStalk σ y) ∧
        Coherent F ∧ FrameModels F B σ

set_option maxHeartbeats 800000 in
theorem log_of_models (setup : Setup) (h : BranchPurity) (hnorm : SmoothNormal)
    (hm : DifferentialModels f) : BranchLogSections f := by
  obtain ⟨A⟩ := RPH.ProjectiveLine.pencil
  intro c hc p l P E _ ρ hρ Ω _ _ _ _ _ q _ hq hn v hv η hη hr
  let κ := (algebraMap (RingOf E f.s l) Ω).comp (algebraMap E (RingOf E f.s l))
  let _ := ρ.toAlgebra
  let _ := κ.toAlgebra
  let _ := (κ.comp ρ).toAlgebra
  have : IsScalarTower K E Ω := .of_algebraMap_eq' rfl
  have : IsScalarTower E (RingOf E f.s l) Ω := .of_algebraMap_eq' rfl
  obtain ⟨W,hW⟩ := show (⊤ : IntermediateField K E).FG from hρ
  let x := ((↑) : (↑W : Set E) → E)
  have hx : IntermediateField.adjoin K (Set.range x) = ⊤ := by
    rw [show Set.range x = (↑W : Set E) from Subtype.range_coe]
    exact hW
  refine ⟨baseValues x Ω,?_⟩
  intro V hV
  obtain ⟨σ,hσ⟩ := field_identification V
  obtain ⟨B⟩ := base_sections V x setup A hV
  obtain ⟨F,he,hu,hs⟩ := hm c hc p l P E ρ hρ Ω η V _ x hx hV B σ hσ
  exact localized_log F B σ hσ he hu (affine_normal hnorm V.X V.π) hx rfl setup h q hq hn hr hs

theorem pole_of_models (setup : Setup) (theoremA : Truncated) (h : BranchPurity)
    (hnorm : SmoothNormal) (hm : DifferentialModels f) : PoleBoundAt f := by
  obtain ⟨A⟩ := RPH.ProjectiveLine.pencil
  exact pole_bound_of_log f setup theoremA A (log_of_models f setup h hnorm hm)

end RPH.LogForm
