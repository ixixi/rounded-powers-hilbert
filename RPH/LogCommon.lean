module

public import RPH.LogAtlas
public import RPH.LogGluing

@[expose] public section


/-! The numerator and denominator of each base coordinate are taken
from one prescribed family of global sections. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.Projection RPH.ModelHeight RPH.Laurent RPH.ModelHeight.Fibre
namespace RPH.LogForm
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
attribute [local instance] FramedOpen.inhabited
variable {K E Ω α : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    [Algebra K E] [Algebra E Ω] [Algebra K Ω]
    {F : ∀ y, LocalData V y} {x : α → E} {B : BaseSections V x} (W : FramedOpen F B)
local notation "valOf" => OAI.NumberTheory.Vojta.value

def frameCoefficient (t : Γ(B.H,⊤)) : Γ(V.X,W.U) :=
  (regular_ratio B.d.b W.a W.ha t).choose

variable [Fintype α]

def baseEquation : BaseForm K x → Γ(V.X,W.U) :=
  BaseForm.localValue (constants V W.U) (frameCoefficient W ∘ B.s) (fun _ => frameCoefficient W B.t)

variable (σ : V.X.functionField ≃+* Ω)
    (hσ : ∀ (U : V.X.Opens) [Nonempty U] (h : supp V.fieldPoint ∈ U) (r : Γ(V.X,U)),
      σ (V.X.germToFunctionField U r) = scalar (evalAt V.fieldPoint) U h r)

omit [Fintype α] in
theorem frame_contains : supp V.fieldPoint ∈ W.U := by
  rw [Dimension.chart_generic V.i V.ι V.inj]
  exact ((genericPoint_spec V.X).mem_open_set_iff W.U.isOpen).mpr (by simpa using W.inhabited)

include hσ in
omit [Fintype α] in
theorem coefficient_generic (t : Γ(B.H,⊤)) :
    valOf B.d.b t V.fieldPoint trivial =
      inField σ W.U (frameCoefficient W t) * valOf B.d.b W.a V.fieldPoint (frame_contains W) := by
  have he := (regular_ratio B.d.b W.a W.ha t).choose_spec _ (frame_contains W)
  change evalAt V.fieldPoint (B.d.b _ (germ B.H t _ trivial)) = _
  have h : inField σ W.U = scalar (evalAt V.fieldPoint) W.U (frame_contains W) :=
    RingHom.ext (hσ W.U _)
  rw [← he,map_smul,smul_eq_mul,map_mul,h]
  rfl

include hσ in
omit [Fintype α] in
theorem coordinate_generic :
    inField σ W.U (frameCoefficient W B.t) ≠ 0 ∧
    ∀ i, inField σ W.U (frameCoefficient W (B.s i)) =
      inField σ W.U (frameCoefficient W B.t) * algebraMap E Ω (x i) := by
  have ht := B.ht
  rw [coefficient_generic W σ hσ] at ht
  refine ⟨left_ne_zero_of_mul ht,fun i => ?_⟩
  have he := (div_eq_iff B.ht).mp (B.ratio i)
  rw [coefficient_generic W σ hσ,coefficient_generic W σ hσ] at he
  apply mul_right_cancel₀ (right_ne_zero_of_mul ht)
  rw [he,← mul_assoc,mul_comm (algebraMap E Ω _)]

variable [IsScalarTower E (RingOf E f.s l) Ω] [IsScalarTower K E Ω]
    (hρ : ρ = algebraMap K E)
include hσ hρ

theorem base_denominators (hx : IntermediateField.adjoin K (Set.range x) = ⊤) :
    let _ := (inField σ W.U).toAlgebra
    Denominators Ω E (baseEquation W) := by
  let _ := (inField σ W.U).toAlgebra
  exact denominators x hx (constants V W.U) (frameCoefficient W ∘ B.s)
    (fun _ => frameCoefficient W B.t)
    (fun c => (hσ W.U (frame_contains W) _).trans (constants_at_field W.U hρ _ c))
    (coordinate_generic W σ hσ).2

theorem base_degree (b : BaseForm K x) :
    inField σ W.U (baseEquation W b) =
      algebraMap E Ω (MvPolynomial.aeval x b.P) *
        inField σ W.U (frameCoefficient W B.t) ^ (Fintype.card α * b.N) := by
  let _ := (inField σ W.U).toAlgebra
  have h := BaseForm.evaluate (x := x) (Ω := Ω) (constants V W.U) (frameCoefficient W ∘ B.s)
    (fun _ => frameCoefficient W B.t)
    (fun c => (hσ W.U (frame_contains W) _).trans (constants_at_field W.U hρ _ c))
    (coordinate_generic W σ hσ).2 b.P b.N b.bound
  rw [Finset.prod_const,Finset.card_univ,← pow_mul] at h
  exact h

end RPH.LogForm
