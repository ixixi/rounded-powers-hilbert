module

public import RPH.LogFrames
public import RPH.LogCommon

@[expose] public section


/-! The finite family of regular equations on the smooth projective
cover. Neither the pole exponent nor the auxiliary forms are inputs. -/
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


def RegularEquations (T : Finset (FramedOpen F B)) : Prop :=
  let C : T → Type := fun i : T => Γ(V.X,i.val.U)
  ∃ (s : Finset (BaseForm K x)) (m : ℕ) (w u : ∀ i, C i),
    ∀ i : T, let g := inField σ i.val.U
             g (w i) = i.val.e ∧ g (u i) = V.ι V.ξ *
               g (w i ^ m * (∏ b ∈ s, baseEquation i.val b) ^ m * i.val.d ^ m)

variable [IsScalarTower K E Ω] [IsScalarTower E (RingOf E f.s l) Ω]
    [Algebra (TorusField E f.s l) Ω] [IsScalarTower (RingOf E f.s l) (TorusField E f.s l) Ω]
    [FiniteDimensional (TorusField E f.s l) Ω]
    (hσ : ∀ (U : V.X.Opens) [Nonempty U] (h : supp V.fieldPoint ∈ U) (r : Γ(V.X,U)),
      σ (V.X.germToFunctionField U r) = scalar (evalAt V.fieldPoint) U h r)
    (hc : ∀ y, (F y).embed = fromStalk σ y) (hcoh : Coherent F)
    (hnorm : ∀ U : V.X.Opens, IsAffineOpen U → Nonempty U → IsIntegrallyClosed Γ(V.X,U))
    (hx : IntermediateField.adjoin K (Set.range x) = ⊤) (hρ : ρ = algebraMap K E)
    (setup : Setup) (h : BranchPurity) (q : Ideal (integralClosure (RingOf E f.s l) Ω)) [q.IsPrime]
    (hq : q.height = 1) (hn : ¬ Algebra.IsEtaleAt (RingOf E f.s l) q)
    (hr : ∀ r : Ideal (integralClosure (RingOf E f.s l) Ω), r.IsPrime →
      r.height = 1 → r ≠ q → LocalFraction r η)
include hσ hc hcoh hnorm hx hρ setup h hq hn hr

set_option maxHeartbeats 850000 in
theorem regular_equations :
    ∃ T : Finset (FramedOpen F B), (∀ y : V.X, ∃ W ∈ T, y ∈ W.U) ∧ RegularEquations F B σ T := by
  obtain ⟨T,hT⟩ := finite_frames F B setup hcoh
  let C : T → Type := fun i : T => Γ(V.X,i.val.U)
  let _ : ∀ i, Algebra (C i) Ω := fun i : T => (inField σ i.val.U).toAlgebra
  have : ∀ i, IsDomain (C i) := fun i : T => inferInstanceAs (IsDomain Γ(V.X,i.val.U))
  have : ∀ i, IsFractionRing (C i) Ω := fun i : T => fraction_affine σ i.val.affine
  have : ∀ i, IsNoetherianRing (C i) := fun i : T => frame_noetherian F B i.val
  have : ∀ i, IsIntegrallyClosed (C i) := fun i : T => hnorm _ i.val.affine i.val.inhabited
  have hf := fun i : T => open_equations σ _ F hc i.val.affine _ _ i.val.he i.val.hd
  have ha := fun i : T => base_denominators i.val σ hσ hρ hx
  refine ⟨T,hT,cover_equations (I := ↥T) F C (fun i : T => i.val.e) (fun i : T => i.val.d)
    (fun i : T => baseEquation i.val) ?_ ?_⟩
  · intro i r hmax
    obtain ⟨y,he,_⟩ := hf i r hmax.isPrime
    exact ⟨y,he⟩
  · intro i r hp h1 hu hd hb
    obtain ⟨y,he,hD⟩ := hf i r hp
    exact ⟨y,he,horizontal_adapted F h q hq hn hr h1 hu he hD hd (ha i) hb⟩

end RPH.LogForm
