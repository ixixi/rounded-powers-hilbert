module

public import RPH.LogPairing

@[expose] public section


/-! The rational top form gives one frame on a dense open. Every local
ratio to that frame is the determinant times a multiple of the boundary. -/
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
    {H : V.X.Modules} {σ : V.X.functionField ≃+* Ω} (hσ : Compatible V σ)
    [Algebra K Ω] [Fintype ι] [DecidableEq ι] (setup : Setup)
    {d : Metric V.π H} {b : Basis ι Ω (KaehlerDifferential K Ω)} {β κ : Ω}

def RealizesTop (σ : V.X.functionField ≃+* Ω) (v : ι → KaehlerDifferential K Ω)
    (d : Metric V.π H) (R : RationalFrame (V := V) (H := H)) : Prop :=
  ∀ (y : V.X) (U : RationalFrame (V := V) (H := H)), y ∈ U.U →
    ∀ (A : Basis ι Ω (KaehlerDifferential K Ω)) (δ : O y),
      DifferentialFrame (fromStalk σ y).range A → idealAt V.D y = Ideal.span {δ} →
      ∃ a : O y, R.ratio U d = A.det v * fromStalk σ y δ * fromStalk σ y a

omit [NumberField K] in
theorem det_switch (A : Basis ι Ω (KaehlerDifferential K Ω)) (v : ι → KaehlerDifferential K Ω) :
    b.det v = b.det A * A.det v := by
  rw [Basis.det_apply,Basis.det_apply,Basis.det_apply,← Matrix.det_mul,Basis.toMatrix_mul_toMatrix]

include hσ setup in
theorem rational_top (hH : IsLine H) (hh : TopValues σ d b β κ) (hβ : β ≠ 0)
    (v : ι → KaehlerDifferential K Ω)
    (A₀ : Basis ι Ω (KaehlerDifferential K Ω)) (δ₀ : O (supp V.fieldPoint))
    (hA₀ : DifferentialFrame (fromStalk σ (supp V.fieldPoint)).range A₀)
    (hδ₀ : idealAt V.D (supp V.fieldPoint) = Ideal.span {δ₀}) (hv : A₀.det v ≠ 0) :
    ∃ R : RationalFrame (V := V) (H := H), RealizesTop σ v d R := by
  obtain ⟨U,hU,t,ht⟩ := (setup.line V.X).frame H hH (supp V.fieldPoint)
  obtain ⟨a,ha⟩ := hh _ A₀ δ₀ ⟨U,hU,t,ht⟩ hU hA₀ hδ₀
  have hκ : κ ≠ 0 := by
    intro hk
    apply mul_ne_zero hβ (b.isUnit_det A₀).ne_zero
    rw [ha,hk,zero_mul,zero_mul,zero_mul]
  have hn : b.det v ≠ 0 := by rw [det_switch A₀]; exact mul_ne_zero (b.isUnit_det A₀).ne_zero hv
  obtain ⟨R,hR⟩ := frame_of_value d hσ setup hH (div_ne_zero (mul_ne_zero hβ hn) hκ)
  refine ⟨R,fun y U hu A δ hA hδ => ?_⟩
  obtain ⟨g,hg⟩ := hh y A δ U hu hA hδ
  have hU : U.generic d ≠ 0 :=
    ((setup.fibre d.b V.fieldPoint).unit U.t U.mem (U.gen _ _)).ne_zero
  refine ⟨g,?_⟩
  rw [RationalFrame.ratio,hR,div_eq_iff hU,div_eq_iff hκ,det_switch A,← mul_assoc,hg]
  ring

end RPH.LogForm
