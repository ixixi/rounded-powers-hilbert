module

public import RPH.HeightBigCover
public import RPH.LogLaurent

@[expose] public section


/-! The field generators can be taken on the target: a transcendence
basis of the parameter field together with t and Z. The finite covering
extension requires no new coordinates. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.Projection RPH.Laurent RPH.Series RPH.LogForm
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
variable {K E Ω I : Type} [Field K] [NumberField K] [Field E] [Field Ω] {ρ : K →+* E}

open scoped IntermediateField.algebraAdjoinAdjoin in
omit [NumberField K] in
theorem parameter_basis (hρ : FiniteParameters ρ) :
    let _ := ρ.toAlgebra
    ∃ (I : Type) (_ : Fintype I) (u : I → E), IsTranscendenceBasis K u := by
  intro _
  obtain ⟨W,hW⟩ := hρ
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K (↑W : Set E)) E := by
    rw [hW]
    exact ⟨fun x => isAlgebraic_algebraMap (⟨x,by simp⟩ : (⊤ : IntermediateField K E))⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin K (↑W : Set E)) E :=
    Algebra.IsAlgebraic.trans _ (IntermediateField.adjoin K (↑W : Set E)) E
  obtain ⟨T,hT,h⟩ := exists_isTranscendenceBasis_subset (R := K) (↑W : Set E)
  exact ⟨T,(W.finite_toSet.subset hT).fintype,_,h⟩

variable {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {η : Ω}
    [Algebra (TorusField E f.s l) Ω]
    [IsScalarTower (RingOf E f.s l) (TorusField E f.s l) Ω]
    [FiniteDimensional (TorusField E f.s l) Ω]
local notation "R₀" => RingOf E f.s l
local notation "κ₀" => RingHom.comp (algebraMap R₀ Ω) (algebraMap E R₀)

theorem base_coordinates (hρ : FiniteParameters ρ) :
    let _ := (RingHom.comp κ₀ ρ).toAlgebra
    ∃ W : Finset Ω,
      Algebra.IsAlgebraic (IntermediateField.adjoin K (↑W : Set Ω)) Ω ∧
      ∀ w ∈ W, (∃ e, κ₀ e = w) ∨
        (∃ j : Index f.s l, algebraMap R₀ Ω (monomial E f.s l j) = w) := by
  intro _
  let _ := ρ.toAlgebra
  let _ := (κ₀).toAlgebra
  have : IsScalarTower K E Ω := .of_algebraMap_eq' rfl
  have : IsScalarTower E R₀ Ω := .of_algebraMap_eq' rfl
  obtain ⟨I,hI,u,hu⟩ := parameter_basis hρ
  let v : I ⊕ Fin f.s ⊕ Fin l → Ω :=
    Sum.elim (κ₀ ∘ u) (Sum.elim (torusIn E Ω l) (affineIn E Ω f.s))
  have h : IsTranscendenceBasis K v := laurent_basis (s := f.s) (l := l) hu
  refine ⟨Finset.univ.image v,?_,?_⟩
  · rw [Finset.coe_image,Finset.coe_univ,Set.image_univ]
    exact h.isAlgebraic_field
  intro w hw
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
  rcases i with i | i | i
  · exact Or.inl ⟨u i,rfl⟩
  · exact Or.inr ⟨.inl (i,true),rfl⟩
  · exact Or.inr ⟨.inr i,rfl⟩

namespace Cover


theorem big_of_coordinates (P : Split (f.W c) p l) (η : Ω) (setup : Setup) (hρ : FiniteParameters ρ) :
    ∃ B : Finset E, ∀ V : Cover f P ρ η,
    ∀ {H : V.X.Modules}, IsLine H → ∀ (b : StalkCoordinates H) (s₀ : Γ(H,⊤)),
    OAI.NumberTheory.Vojta.value b s₀ V.fieldPoint trivial ≠ 0 →
    (∀ e ∈ B, ∃ s : Γ(H,⊤), OAI.NumberTheory.Vojta.value b s V.fieldPoint trivial /
      OAI.NumberTheory.Vojta.value b s₀ V.fieldPoint trivial = κ₀ e) →
    (∀ j, ∃ s : Γ(H,⊤), OAI.NumberTheory.Vojta.value b s V.fieldPoint trivial /
      OAI.NumberTheory.Vojta.value b s₀ V.fieldPoint trivial = V.ι (V.u j)) →
    Big V.π H := by
  obtain ⟨W,ha,hW⟩ := base_coordinates (f := f) (l := l) (Ω := Ω) hρ
  let B := W.preimage κ₀ (κ₀).injective.injOn
  refine ⟨B,?_⟩
  intro V H hh b s₀ h₀ he hu
  apply V.big_of_generating_ratios setup hh W ha b s₀ h₀
  intro w hw
  rcases hW w hw with ⟨e,rfl⟩ | ⟨j,rfl⟩
  · exact he e (Finset.mem_preimage.mpr hw)
  · rw [← V.hu]
    exact hu _

end Cover
end RPH.ModelHeight
