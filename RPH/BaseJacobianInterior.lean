module

public import RPH.BaseJacobianAt
public import RPH.BasePullIdeal

@[expose] public section


/-! A single effective divisor on the smooth base and its actual
inverse image. The equality of principal ideals on the interior
uses the coefficient entering the pole estimate. -/
noncomputable section
open Module CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.LogForm RPH.Projection RPH.Laurent RPH.Series
open scoped Classical
namespace RPH.ModelHeight.OverBase
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Base.ring Base.alg Base.ft Base.dom Base.integral Base.op Base.proper Base.sm
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral Cover.op Cover.proper Cover.sm
variable {K E Ω I : Type} [Field K] [Field E] [Field Ω] {ρ : K →+* E} {x : I → E}
    {B : Base ρ x} [NumberField K] {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K}
    {P : Split (f.W c) p l} [Algebra (RingOf E f.s l) Ω] {η : Ω} {V : Cover f P ρ η}
    {σ : V.X.functionField ≃+* Ω} {β : B.X.functionField ≃+* E} (τ : OverBase V B)
    [Algebra K E] [Algebra K Ω] [Algebra E Ω] {n : ℕ}

/-- The Jacobian and the corrected base coefficient are both nonzero
and regular. The same product represents J and E₀ up to local units. -/
def JacobianDecomposition (σ : V.X.functionField ≃+* Ω) (β : B.X.functionField ≃+* E)
    (g : V.X ⟶ ChartTarget.space B.X f.s l) (u : Fin n → E) (v : B.X → Fin n → E)
    (L : ∀ y, LocalData V y) : Prop :=
  ∃ (A : B.X.IdealSheafData) (b : B.X → Basis (Fin n) E (KaehlerDifferential K E)),
    IsEffectiveCartier A ∧ IsEffectiveCartier (A.comap τ.proj) ∧
    (∀ y, DifferentialFrame (fromStalk β y).range (b y)) ∧
    (∀ y, ∃ r, idealAt A y = Ideal.span {r} ∧
      fromStalk β y r = correctedBase (b y) u (v y)) ∧
    ∀ y : V.X, y ∉ V.D.support → ∃ j r : O y,
      τ.JacobianAt σ β g y (b (τ.proj y)) j ∧ j ≠ 0 ∧ r ≠ 0 ∧
      idealAt (A.comap τ.proj) y = Ideal.span {r} ∧
      fromStalk σ y r = algebraMap E Ω (correctedBase (b (τ.proj y)) u (v (τ.proj y))) ∧
      Related (fromStalk σ y) (L y).j (fromStalk σ y (j*r)) ∧
      Related (fromStalk σ y) (L y).zeroEquation (fromStalk σ y (j*r)) ∧
      Ideal.span {zeroCoefficient L y} = Ideal.span {j} * idealAt (A.comap τ.proj) y

variable [IsScalarTower K E Ω] [IsScalarTower E (RingOf E f.s l) Ω]
    [Algebra (TorusField E f.s l) Ω] [IsScalarTower (RingOf E f.s l) (TorusField E f.s l) Ω]
    [FiniteDimensional (TorusField E f.s l) Ω]

set_option maxHeartbeats 1300000 in
theorem jacobian_decomposition (setup : Setup) (hσ : Compatible V σ)
    (hρ : ρ = algebraMap K E) {g : V.X ⟶ ChartTarget.space B.X f.s l} (hg : τ.ZeroChart g)
    {u : Fin n → E} (hu : IsTranscendenceBasis K u) (hβ : B.Compatible β)
    {v : B.X → Fin n → E} (hv : ∀ y i, Infinity (fromStalk β y).range (u i) (v y i))
    {L : ∀ y, LocalData V y} (he : ∀ y, (L y).embed = fromStalk σ y)
    (hj : ∀ y, JEquation σ u y (L y).j) :
    τ.JacobianDecomposition σ β g u v L := by
  obtain ⟨A,D,b,hA,hD,hp,hb,ha,hd⟩ := τ.corrected_divisor hβ hσ hρ hu hv
  rw [hp.eq_comap] at hD hd
  refine ⟨A,b,hA,hD,hb,ha,fun y hy => ?_⟩
  obtain ⟨r,hr,hr'⟩ := hd y
  rw [← IsScalarTower.algebraMap_eq E (RingOf E f.s l) Ω] at hr'
  obtain ⟨j,hjac,hf⟩ := τ.factor_at setup hσ hβ hg y hy _ (hb _) _ (hv _) r hr' (hj y)
  have hne : fromStalk σ y j * fromStalk σ y r ≠ 0 := by
    obtain ⟨z,hz⟩ := hf
    have h := (L y).j_ne_zero
    rw [hz,map_mul] at h
    exact left_ne_zero_of_mul h
  have hz : Related (fromStalk σ y) (L y).zeroEquation (fromStalk σ y (j*r)) := by
    obtain ⟨w,hw⟩ := Cover.infinity_units setup hy (L y)
    refine related_trans (y := (L y).j) ⟨w,?_⟩ hf
    rw [LocalData.zeroEquation,he,hw]
  refine ⟨j,r,hjac,fun h => left_ne_zero_of_mul hne (by rw [h,map_zero]),
    fun h => right_ne_zero_of_mul hne (by rw [h,map_zero]),hr,hr',hf,hz,?_⟩
  let _ := (fromStalk σ y).toAlgebra
  have := fraction_stalk σ y
  have hi : Function.Injective (fromStalk σ y) := IsFractionRing.injective _ _
  have hzero : fromStalk σ y (zeroCoefficient L y) = (L y).zeroEquation := by
    rw [← he]
    exact (L y).regular_zero.choose_spec
  rw [hr,Ideal.span_singleton_mul_span_singleton]
  apply related_ideal hi
  rw [hzero]
  exact hz

end RPH.ModelHeight.OverBase
