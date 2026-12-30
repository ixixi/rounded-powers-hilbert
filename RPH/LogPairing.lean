module

public import RPH.LogCut

@[expose] public section


/-! Compute the action of a generic functional on the actual canonical
line tensored with the line cutting the boundary. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta Module
open RPH.Projection RPH.ModelHeight RPH.Laurent RPH.Series RPH.ModelHeight.Fibre
open RPH.ModelHeight.Cover
open scoped Classical
namespace RPH.LogForm
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
variable {K E Ω ι : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    {H B C : V.X.Modules} {σ : V.X.functionField ≃+* Ω} (hσ : Compatible V σ)
    [Algebra K Ω] [Fintype ι] [DecidableEq ι]
    (d : Metric V.π H) {b : Basis ι Ω (KaehlerDifferential K Ω)}

def TopValues (σ : V.X.functionField ≃+* Ω) (d : Metric V.π H)
    (b : Basis ι Ω (KaehlerDifferential K Ω)) (β κ : Ω) : Prop :=
  ∀ (y : V.X) (A : Basis ι Ω (KaehlerDifferential K Ω)) (δ : O y)
    (U : RationalFrame (V := V) (H := H)), y ∈ U.U →
    DifferentialFrame (fromStalk σ y).range A → idealAt V.D y = Ideal.span {δ} →
    ∃ a : O y, β * b.det A = κ * U.generic d * fromStalk σ y δ * fromStalk σ y a

include hσ in
theorem top_values (e : H ≅ tensor C B)
    {φ : stalk C (supp V.fieldPoint) →ₗ[O (supp V.fieldPoint)] O (supp V.fieldPoint)}
    {ψ : StalkCoordinates B} {β : Ω} (hc : CanonicalValues σ b φ) (hb : CutValues σ ψ β) :
    ∃ κ : Ω, TopValues σ d b β κ := by
  obtain ⟨F,hF⟩ := tensor_eval (σ := evalAt V.fieldPoint) e φ (ψ _).toLinearMap
  obtain ⟨κ,hκ⟩ := eval_scalar F d.b
  refine ⟨κ,fun y A δ U hy hA hδ => ?_⟩
  obtain ⟨W,hw,hyW,u,a,he⟩ := hb y δ hδ
  obtain ⟨Z,hz,hyZ,i,s,hs⟩ := exact_section hc y hyW A hA
  let v := B.presheaf.map i.op u
  have hv : evalAt V.fieldPoint (ψ _ (germ B v _ (field_mem Z))) =
      value ψ u V.fieldPoint (field_mem W) := by
    exact congrArg (fun z => evalAt V.fieldPoint (ψ _ z))
      (B.presheaf.germ_res_apply i _ (field_mem Z) u)
  obtain ⟨r,hr⟩ := hF Z (field_mem Z) s v
  have ht : κ * value d.b r V.fieldPoint (field_mem Z) =
      b.det A * value ψ u V.fieldPoint (field_mem W) :=
    (hκ Z (field_mem Z) r).symm.trans (hr.trans (congrArg₂ (· * ·) hs hv))
  have : Nonempty U.U := ⟨⟨_,hy⟩⟩
  obtain ⟨a',_,he'⟩ := section_at hσ d.b y U.t r hy hyZ (U.gen _ _)
  refine ⟨a * a',?_⟩
  rw [he,show _ * _ * b.det A = fromStalk σ y (δ * a) *
    (b.det A * value ψ u V.fieldPoint (field_mem W)) from mul_right_comm _ _ _ |>.trans
      (mul_assoc _ _ _),← ht,he',map_mul,map_mul,RationalFrame.generic]
  ring

end RPH.LogForm
