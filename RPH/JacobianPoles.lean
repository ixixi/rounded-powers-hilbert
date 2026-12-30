module

public import RPH.PoleStep
public import RPH.BaseJacobianEquations
public import RPH.BasePullLog
public import RPH.BasePullPole

@[expose] public section


/-! Applying the Jacobian decomposition and the vertical correction
to the same logarithmic frames, using the local height of the pole divisor at the same centers. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.LogForm RPH.Projection RPH.Laurent RPH.Series RPH.DivisorOrder
open scoped Classical
namespace RPH.ModelHeight.OverBase
open Cover
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Base.ring Base.alg Base.ft Base.dom Base.integral Base.op Base.proper Base.sm
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral Cover.op Cover.proper Cover.sm Family.ft
variable {K E Ω I : Type} [Field K] [Field E] [Field Ω] {ρ : K →+* E} {x : I → E}
    {B : Base ρ x} [NumberField K] {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K}
    {P : Split (f.W c) p l} [Algebra (RingOf E f.s l) Ω] {η : Ω} {V : Cover f P ρ η}
    (τ : OverBase V B) [Fintype I] [Algebra (TorusField E f.s l) Ω]
    [IsScalarTower (RingOf E f.s l) (TorusField E f.s l) Ω]
    [FiniteDimensional (TorusField E f.s l) Ω]
local notation "κ₀" => RingHom.comp (algebraMap (RingOf E f.s l) Ω)
  (algebraMap E (RingOf E f.s l))

set_option maxHeartbeats 1800000 in
theorem jacobian_poles (setup : Setup) (h : BranchPurity) (hreg : RegularFactorial)
    (q : Ideal (integralClosure (RingOf E f.s l) Ω)) [q.IsPrime]
    (hq : q.height = 1) (hn : ¬ Algebra.IsEtaleAt (RingOf E f.s l) q)
    (hr : ∀ r : Ideal (integralClosure (RingOf E f.s l) Ω), r.IsPrime →
      r.height = 1 → r ≠ q → LocalFraction r η) :
    let _ := ρ.toAlgebra
    let _ := (κ₀).toAlgebra
    let _ := ((κ₀).comp ρ).toAlgebra
    IntermediateField.adjoin K (Set.range x) = ⊤ →
      ∀ (σ : V.X.functionField ≃+* Ω), Compatible V σ →
      ∀ L : ∀ y, LocalData V y, (∀ y, (L y).embed = fromStalk σ y) → Coherent L →
      Paired L → ∀ {n : ℕ} {u : Fin n → E} {g : V.X ⟶ ChartTarget.space B.X f.s l}
        {β : B.X.functionField ≃+* E} {v : B.X → Fin n → E},
        τ.ZeroChart g → IsTranscendenceBasis K u → B.Compatible β →
        (∀ y i, Infinity (fromStalk β y).range (u i) (v y i)) →
        (∀ y, JEquation σ u y (L y).j) →
        ∃ (r : V.R) (hr : r ≠ 0), (V.localize r hr).LogSections := by
  intro _ _ _ hx σ hσ L he hcoh hpair n u g β v hg hu hβ hv hj
  have : IsScalarTower K E Ω := .of_algebraMap_eq' rfl
  have : IsScalarTower E (RingOf E f.s l) Ω := .of_algebraMap_eq' rfl
  obtain ⟨A⟩ := RPH.ProjectiveLine.pencil
  obtain ⟨M,F,j,hF,hj',hc⟩ := τ.segre A setup
  have H := τ.jacobian_decomposition setup hσ rfl hg hu hβ hv he hj
  obtain ⟨J⟩ := H.pole_equations M F j hj' hσ he hcoh hreg hx rfl setup h q hq hn hr
  obtain ⟨D,hd,hv'⟩ := τ.vertical hσ setup hF (fun i => ⟨j i,hj' i⟩) hc J.form
  obtain ⟨T,hT,_⟩ := τ.corrected_charts hj' hσ rfl setup J D hv'
  obtain ⟨H,hH,d,b,R,S,hb,hregular,hinside⟩ := hpair
  obtain ⟨U,hU,ho,_⟩ := outside_poles d b R S setup hreg hσ he hregular hd T hT
  exact log_sections b S d setup hH hb hinside U hU ho

end RPH.ModelHeight.OverBase
