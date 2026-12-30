module

public import RPH.BaseJacobianInterior
public import RPH.BaseJacobianOrder

@[expose] public section


/-! At a horizontal pole all nonzero elements of the base field are
units, so the pulled back corrected base factor is a unit. Transfer
the vanishing order to the Jacobian and then to the affine equation. -/
noncomputable section
open Module CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.LogForm RPH.Projection RPH.Laurent RPH.Series RPH.DivisorOrder
open scoped Classical
namespace RPH.ModelHeight.OverBase
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Base.ring Base.alg Base.ft Base.dom Base.integral Base.op Base.proper Base.sm
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral Cover.op Cover.proper Cover.sm
variable {K E Ω I : Type} [Field K] [Field E] [Field Ω] {ρ : K →+* E} {x : I → E}
    {B : Base ρ x} [NumberField K] {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K}
    {P : Split (f.W c) p l} [Algebra (RingOf E f.s l) Ω] {η : Ω} {V : Cover f P ρ η}
    {σ : V.X.functionField ≃+* Ω} {β : B.X.functionField ≃+* E} {τ : OverBase V B}
    [Algebra K E] [Algebra K Ω] [Algebra E Ω] {n : ℕ}
    {g : V.X ⟶ ChartTarget.space B.X f.s l} {u : Fin n → E} {v : B.X → Fin n → E}
    {L : ∀ y, LocalData V y} {y : V.X}

theorem JacobianDecomposition.horizontal (H : τ.JacobianDecomposition σ β g u v L)
    (he : (L y).embed = fromStalk σ y) (hy : y ∉ V.D.support)
    (hE : ∀ a, algebraMap E Ω a ∈ (L y).embed.range) (ha : (L y).Adapted) :
    ∃ (b : Basis (Fin n) E (KaehlerDifferential K E)) (j : O y),
      τ.JacobianAt σ β g y b j ∧ j ≠ 0 ∧ (L y).JacobianOrder j ∧
      Related (L y).embed (L y).zeroEquation ((L y).embed j) := by
  obtain ⟨_,b,_,_,_,_,h⟩ := H
  obtain ⟨j,r,hj,hne,hr,_,hr',hf,hz,_⟩ := h y hy
  let _ := (L y).oa
  have := (L y).frac
  have hi : Function.Injective (L y).embed := IsFractionRing.injective _ _
  rw [← he] at hr' hf hz
  let z := correctedBase (b (τ.proj y)) u (v (τ.proj y))
  have hn : z ≠ 0 := by
    intro e
    apply hr
    exact hi (hr'.trans ((congrArg (algebraMap E Ω) e).trans
      ((map_zero _).trans (map_zero _).symm)))
  obtain ⟨r',hr''⟩ := hE z⁻¹
  have hunit : IsUnit r := by
    have eq : r*r' = 1 := by
      apply hi
      rw [map_mul,hr',hr'',← map_mul,mul_inv_cancel₀ hn,map_one,map_one]
    exact isUnit_of_mul_isUnit_left (eq.symm ▸ isUnit_one : IsUnit (r*r'))
  have hrel : Related (L y).embed ((L y).embed (j*r)) ((L y).embed j) :=
    ⟨hunit.unit,map_mul _ _ _⟩
  exact ⟨_,j,hj,hne,(L y).jacobian_order ha (related_trans hf hrel),related_trans hz hrel⟩

variable [IsScalarTower K E Ω] [IsScalarTower E (RingOf E f.s l) Ω]
    [Algebra (TorusField E f.s l) Ω] [IsScalarTower (RingOf E f.s l) (TorusField E f.s l) Ω]
    [FiniteDimensional (TorusField E f.s l) Ω]

set_option maxHeartbeats 950000 in
theorem JacobianDecomposition.horizontal_mem (H : τ.JacobianDecomposition σ β g u v L)
    (he : (L y).embed = fromStalk σ y) (setup : Setup) (h : BranchPurity)
    (q : Ideal (integralClosure (RingOf E f.s l) Ω)) [q.IsPrime]
    (hq : q.height = 1) (hn : ¬ Algebra.IsEtaleAt (RingOf E f.s l) q)
    (hr : ∀ r : Ideal (integralClosure (RingOf E f.s l) Ω), r.IsPrime →
      r.height = 1 → r ≠ q → LocalFraction r η)
    {C W : Type} [CommRing C] [Algebra C Ω] [IsDomain C]
    [IsNoetherianRing C] [IsIntegrallyClosed C] [IsFractionRing C Ω]
    {r : Ideal C} [r.IsPrime] (h1 : r.height = 1) (hu : ¬LocalFraction r η)
    {e : C} (hs : SameEquation L (algebraMap C Ω e) r y)
    {D : C} (hD : BoundaryEquation L D y) (hd : D ∉ r)
    {A : W → C} (hA : Denominators Ω E A) (ha : ∀ b, A b ∉ r) : e ∈ r := by
  have hy : y ∉ V.D.support := by
    apply ((setup.line V.X).ideal V.D).1 y |>.mpr
    rw [(L y).boundary,Ideal.span_singleton_eq_top]
    exact off_boundary L hs hD hd
  obtain ⟨_,j,_,_,ho,w,hw⟩ := H.horizontal he hy (parameter_regular L hs hA ha)
    (horizontal_adapted L h q hq hn hr h1 hu hs hD hd hA ha)
  obtain ⟨φ,t,hφ,hp,_,ht⟩ := hs
  let _ := (L y).oa
  have := (L y).frac
  have hi : Function.Injective (L y).embed := IsFractionRing.injective _ _
  have eq : φ e = j * w * t := hi (by rw [hφ,ht,hw,map_mul,map_mul])
  apply hp
  rw [eq]
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ ho.vanishes)

end RPH.ModelHeight.OverBase
