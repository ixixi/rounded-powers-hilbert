module

public import RPH.ModelHeightRational

@[expose] public section


/-! Local arithmetic frames and their equations on a common model. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.ModelHeight.Fibre RPH.Projection RPH.Laurent RPH.LogForm
open scoped Classical
namespace RPH.ModelHeight.Cover
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    {H : V.X.Modules} (d : Metric V.π H)
local notation "valOf" => OAI.NumberTheory.Vojta.value

variable (N : Arithmetic V.π)

theorem equation_near (setup : Setup) (g : N.Y ⟶ d.m.Y) (hg : N.j ≫ g = d.m.j) (z : V.X) :
    ∃ (U : N.Y.Opens) (_ : N.j z ∈ U) (A : RationalFrame (V := V) (H := H)),
      z ∈ A.U ∧ ∀ (x : Pt V.π K) (v : FinitePlace K) (y : sp (Ov v.maximalIdeal) ⟶ N.Y),
        N.Extends x v y → supp y ∈ U →
        ∃ h : supp x.val ∈ A.U, ∀ a, d.Equation x a v (a / A.value d x h) := by
  obtain ⟨W,hw,t,ht⟩ := (setup.line _).frame d.m.ext d.m.line (d.m.j z)
  have : Nonempty (d.m.j ⁻¹ᵁ W) := ⟨⟨z,hw⟩⟩
  let A : RationalFrame (V := V) (H := H) :=
    ⟨d.m.j ⁻¹ᵁ W,field_mem _,restrictSection d.m t,
      fun z hz => pull_generator d.m.ident t z hz (ht _ hz)⟩
  refine ⟨g ⁻¹ᵁ W,?_,A,hw,?_⟩
  · change (N.j ≫ g) z ∈ W
    rw [hg]
    exact hw
  intro x v y hy h
  have he : OAI.NumberTheory.Vojta.Extends d.m x v.maximalIdeal (y ≫ g) := by
    unfold OAI.NumberTheory.Vojta.Extends
    rw [← Category.assoc,hy,Category.assoc,Category.assoc,hg]
  obtain ⟨hp,_⟩ := extension_lift d.m.j x.val v (y ≫ g) he W h
  exact ⟨hp, fun a => ⟨y ≫ g,he,W,h,t,ht,hp,rfl⟩⟩

end RPH.ModelHeight.Cover
