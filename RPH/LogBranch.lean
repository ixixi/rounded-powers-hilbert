module

public import RPH.LogLocalized
public import RPH.HeightBigGlueCoordinates

@[expose] public section


/-! Choose the parameter coordinates before the resolution, the finite
affine cover on the resolved model, and the open chart of the lift
after all equations have been fixed. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.Projection RPH.ModelHeight RPH.Laurent RPH.ModelHeight.Fibre RPH.DivisorOrder RPH.Series
namespace RPH.LogForm
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
attribute [local instance] FramedOpen.inhabited
variable {K E Ω α : Type} [Field K] [NumberField K] [Field E] [Field Ω] [Fintype α]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    [Algebra K E] [Algebra E Ω] [Algebra K Ω]
    (F : ∀ y, LocalData V y) {x : α → E} (B : BaseSections V x)
    (σ : V.X.functionField ≃+* Ω)



def FrameModels : Prop :=
  ∀ (T : Finset (FramedOpen F B)), (∀ y : V.X, ∃ W ∈ T, y ∈ W.U) →
    let C : T → Type := fun i : T => Γ(V.X,i.val.U)
    let _ : ∀ i, Algebra (C i) Ω := fun i : T => (inField σ i.val.U).toAlgebra
    ∀ (s : Finset (BaseForm K x)) (m : ℕ) (w u : ∀ i, C i),
      (∀ i, let g := algebraMap (C i) Ω
            g (w i) = i.val.e ∧ g (u i) = V.ι V.ξ *
              g (w i ^ m * (∏ b ∈ s, baseEquation i.val b) ^ m * i.val.d ^ m)) →
      ∃ (r : V.R) (hr : r ≠ 0), Nonempty (LocalizedModel (I := ↥T) F r hr C w
        (fun i : T => (∏ b ∈ s, baseEquation i.val b) ^ m) (fun i : T => i.val.d) u)

def Compatible (V : Cover f P ρ η) (σ : V.X.functionField ≃+* Ω) : Prop :=
  ∀ (U : V.X.Opens) [Nonempty U] (h : supp V.fieldPoint ∈ U) (r : Γ(V.X,U)),
    σ (V.X.germToFunctionField U r) = scalar (evalAt V.fieldPoint) U h r

variable [IsScalarTower K E Ω] [IsScalarTower E (RingOf E f.s l) Ω]
    [Algebra (TorusField E f.s l) Ω] [IsScalarTower (RingOf E f.s l) (TorusField E f.s l) Ω]
    [FiniteDimensional (TorusField E f.s l) Ω]
    (hσ : Compatible V σ)
    (hc : ∀ y, (F y).embed = fromStalk σ y) (hcoh : Coherent F)
    (hnorm : ∀ U : V.X.Opens, IsAffineOpen U → Nonempty U → IsIntegrallyClosed Γ(V.X,U))
    (hx : IntermediateField.adjoin K (Set.range x) = ⊤) (hρ : ρ = algebraMap K E)
    (setup : Setup) (h : BranchPurity) (q : Ideal (integralClosure (RingOf E f.s l) Ω)) [q.IsPrime]
    (hq : q.height = 1) (hn : ¬ Algebra.IsEtaleAt (RingOf E f.s l) q)
    (hr : ∀ r : Ideal (integralClosure (RingOf E f.s l) Ω), r.IsPrime →
      r.height = 1 → r ≠ q → LocalFraction r η)
include hσ hc hcoh hnorm hx hρ setup h hq hn hr

set_option maxHeartbeats 850000 in
theorem localized_log (models : FrameModels F B σ) :
    ∃ (r : V.R) (hr : r ≠ 0), (V.localize r hr).LogSections := by
  obtain ⟨T,hT,s,m,w,u,he⟩ := regular_equations F B σ hσ hc hcoh hnorm hx hρ setup h q hq hn hr
  let C : T → Type := fun i : T => Γ(V.X,i.val.U)
  let _ : ∀ i, Algebra (C i) Ω := fun i : T => (inField σ i.val.U).toAlgebra
  have : ∀ i, IsFractionRing (C i) Ω := fun i : T => fraction_affine σ i.val.affine
  obtain ⟨r,h₀,⟨M⟩⟩ := models T hT s m w u he
  refine ⟨r,h₀,localized_sections F r h₀ C _ _ _ _ m ?_ M⟩
  intro i
  rw [(V.localize r h₀).pole.trans V.pole.symm]
  exact (he i).2

end RPH.LogForm
