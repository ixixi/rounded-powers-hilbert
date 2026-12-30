module

public import RPH.BasePullVertical

@[expose] public section


/-! The base equation is the product of the prescribed factors,
raised to exactly the common exponent from the pole estimate. -/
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

namespace Base
variable [Fintype I] [Algebra K E]

theorem aggregate_aux {C : Type} [CommRing C] (φ : C →+* E)
    (hf : let _ := φ.toAlgebra
          IsFractionRing C E) (g : K →+* C) (r : C) (t : I → C)
    (hg : ∀ z, φ (g z) = algebraMap K E z) (ht : ∀ i, φ (t i) = φ r * x i)
    (T : Finset (BaseForm K x)) (m : ℕ) :
    φ ((∏ b ∈ T, BaseForm.localValue g t (fun _ => r) b)^m) =
      aeval x (BaseForm.aggregate T m).P * φ r ^ (BaseForm.aggregate T m).order := by
  let _ := φ.toAlgebra
  have : IsFractionRing C E := hf
  rw [← BaseForm.aggregate_eq (Ω := E) (x := x) g t (fun _ => r) hg ht T m]
  exact BaseForm.common_value (Ω := E) (x := x) g t r hg ht _

theorem aggregate (hβ : B.Compatible β) (hρ : ρ = algebraMap K E)
    {v : B.X → I → E} (hv : ∀ y i, Infinity (fromStalk β y).range (x i) (v y i))
    (T : Finset (BaseForm K x)) (m : ℕ) (y : B.X) :
    ∃ (r : O y) (t : I → O y), fromStalk β y r = ∏ i, v y i ∧
      (∀ i, fromStalk β y (t i) = fromStalk β y r * x i) ∧
      fromStalk β y ((∏ b ∈ T, BaseForm.localValue (B.constants y) t (fun _ => r) b)^m) =
        aeval x (BaseForm.aggregate T m).P * (∏ i, v y i) ^ (BaseForm.aggregate T m).order := by
  obtain ⟨r,t,hr,ht⟩ := denominator hv y
  refine ⟨r,t,hr,ht,?_⟩
  rw [← hr]
  exact aggregate_aux (fromStalk β y) (fraction_stalk β y) (B.constants y) r t
    (fun z => (constants_eq hβ y z).trans (DFunLike.congr_fun hρ z)) ht T m

end Base
end RPH.ModelHeight
