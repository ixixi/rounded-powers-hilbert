module

public import RPH.BasePullSquare

@[expose] public section


/-! In the common denominator frame the aggregate of the vertical
equations is a fixed homogeneous equation on the base. -/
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
variable [Fintype I] {v : B.X → I → E}
    (hv : ∀ y i, Infinity (fromStalk β y).range (x i) (v y i))

include hv in
theorem denominator (y : B.X) :
    ∃ (r : O y) (t : I → O y),
      fromStalk β y r = ∏ i, v y i ∧
      ∀ i, fromStalk β y (t i) = fromStalk β y r * x i := by
  let C := (fromStalk β y).range
  obtain ⟨r,hr⟩ := show (∏ i, v y i) ∈ C from
    C.prod_mem fun i _ => (pair_mem (hv y i)).1
  have h (i : I) : fromStalk β y r * x i ∈ C := by
    rw [hr,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),mul_right_comm]
    exact C.mul_mem (pair_mem (hv y i)).2.1 (C.prod_mem fun j _ => (pair_mem (hv y j)).1)
  choose t ht using h
  exact ⟨r,t,hr,ht⟩

variable [Algebra K E] (hρ : ρ = algebraMap K E) (hβ : B.Compatible β)

include hv hβ hρ in
theorem homogeneous (b : BaseForm K x) (y : B.X) :
    aeval x b.P * (∏ i, v y i)^b.order ∈ (fromStalk β y).range := by
  let _ := (fromStalk β y).toAlgebra
  obtain ⟨r,t,hr,ht⟩ := denominator hv y
  refine ⟨BaseForm.localValue (B.constants y) t (fun _ => r) b,?_⟩
  have H := BaseForm.common_value (Ω := E) (x := x) (B.constants y) t r
    (fun z => (constants_eq hβ y z).trans (DFunLike.congr_fun hρ z)) ht b
  rw [← hr]
  exact H

end Base
end RPH.ModelHeight
