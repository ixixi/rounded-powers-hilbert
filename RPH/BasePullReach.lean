module

public import RPH.BasePullLog
public import RPH.BasePullVertical

@[expose] public section


/-! Apply the pole equations with one pulled-back vertical correction.
Its section and the logarithmic frames are fixed before localization. -/
noncomputable section
open Filter Topology CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta MvPolynomial
open RPH.Projection RPH.GenericLaurent RPH.Laurent RPH.Series RPH.ModelHeight.Fibre RPH.LogForm
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Base.ring Base.alg Base.ft Base.dom Base.integral Base.op Base.proper Base.sm
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral Cover.op Cover.proper Cover.sm Family.ft
variable {K E Ω I : Type} [Field K] [Field E] [Field Ω] {ρ : K →+* E} {x : I → E}
    {B : Base ρ x} {β : B.X.functionField ≃+* E}

variable [NumberField K] {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {η : Ω} {V : Cover f P ρ η}
    {σ : V.X.functionField ≃+* Ω} (τ : OverBase V B)
local notation "κ₀" => RingHom.comp (algebraMap (RingOf E f.s l) Ω)
  (algebraMap E (RingOf E f.s l))

namespace OverBase
open RPH.DivisorOrder Cover
variable [Fintype I] [Algebra (TorusField E f.s l) Ω]
    [IsScalarTower (RingOf E f.s l) (TorusField E f.s l) Ω]
    [FiniteDimensional (TorusField E f.s l) Ω]

include τ in
set_option maxHeartbeats 1600000 in
theorem reach (setup : Setup) (h : BranchPurity) (hreg : RegularFactorial)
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
      Paired L → ∃ (r : V.R) (hr : r ≠ 0), (V.localize r hr).LogSections := by
  intro _ _ _ hx σ hσ L he hcoh hpair
  have : IsScalarTower K E Ω := .of_algebraMap_eq' rfl
  have : IsScalarTower E (RingOf E f.s l) Ω := .of_algebraMap_eq' rfl
  obtain ⟨A⟩ := RPH.ProjectiveLine.pencil
  obtain ⟨M,F,u,hF,hu,hc⟩ := τ.segre A setup
  obtain ⟨J⟩ := pole_equations M F L σ u (x := x) hu hσ he hcoh
    (normal_open V hreg) hx rfl setup h q hq hn hr
  obtain ⟨D,hd,_⟩ := τ.vertical hσ setup hF (fun i => ⟨u i,hu i⟩) hc J.form
  obtain ⟨T,hT⟩ := corrected_charts hu hσ rfl setup J D
  obtain ⟨H,hH,d,b,R,S,hb,hregular,hinside⟩ := hpair
  obtain ⟨U,hU,ho⟩ := outside d b R S setup hσ he hregular hd T hT
  exact log_sections b S d setup hH hb hinside U hU ho

end OverBase
end RPH.ModelHeight
