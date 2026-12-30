module

public import RPH.BaseJacobianDivisor
public import RPH.BaseJacobianChart
public import RPH.BaseJacobianFactor

@[expose] public section


/-! The ordinary determinant in local product coordinates on the
interior, compared to the very equation used for E₀. -/
noncomputable section
open Module CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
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
local notation "T" => ChartTarget.space B.X f.s l
local notation "π₀" => ChartTarget.coord B.X f.s l

/-- The rows are the differentials of the pulled back local parameters
on the base and of the finite coordinates on the line factors.
The generic frames are integral exact differential frames at the two
points. -/
def JacobianAt (σ : V.X.functionField ≃+* Ω) (β : B.X.functionField ≃+* E)
    (g : V.X ⟶ T) (y : V.X) (b : Basis (Fin n) E (KaehlerDifferential K E)) (j : O y) : Prop :=
  g ≫ prod.fst = τ.proj ∧
  DifferentialFrame (fromStalk β (τ.proj y)).range b ∧
  ∃ (d : Basis (Slots (Fin n) f.s l) Ω (KaehlerDifferential K Ω))
      (w : Fin n → O (τ.proj y)) (t : Fin f.s → (O y)ˣ) (z : Fin l → O y),
    DifferentialFrame (fromStalk σ y).range d ∧
    (∀ i, b i = KaehlerDifferential.D K E (fromStalk β (τ.proj y) (w i))) ∧
    (∀ i, ChartTarget.PulledCoordinate (g ≫ π₀ (.inl i)) y (t i)) ∧
    (∀ i, ChartTarget.PulledCoordinate (g ≫ π₀ (.inr i)) y (z i)) ∧
    fromStalk σ y j = productJacobian d
      (fun i => fromStalk σ y (τ.proj.stalkMap y (w i)))
      (fun i => fromStalk σ y (t i)) (fromStalk σ y ∘ z)

set_option maxHeartbeats 980000
variable [IsScalarTower K E Ω] [IsScalarTower E (RingOf E f.s l) Ω]
    {g : V.X ⟶ ChartTarget.space B.X f.s l} {u : Fin n → E} (setup : Setup)
    (hσ : Compatible V σ) (hβ : B.Compatible β) (hg : τ.ZeroChart g)

include hσ hβ hg setup in
set_option maxHeartbeats 980000 in
theorem factor_at (y : V.X) (hy : y ∉ V.D.support)
    (b : Basis (Fin n) E (KaehlerDifferential K E))
    (hb : DifferentialFrame (fromStalk β (τ.proj y)).range b)
    (v : Fin n → E) (hv : ∀ i, Infinity (fromStalk β (τ.proj y)).range (u i) (v i))
    (r : O y) (hr : fromStalk σ y r = algebraMap E Ω (correctedBase b u v))
    {e : Ω} (hj : JEquation σ u y e) :
    ∃ j, τ.JacobianAt σ β g y b j ∧ Related (fromStalk σ y) e (fromStalk σ y (j*r)) := by
  obtain ⟨d,a,p,hd,ha,hp,rfl⟩ := hj
  obtain ⟨t,z,ht,hz,ht',hz'⟩ := τ.zero_coordinates hσ hg y hy
  have h (i) : ∃ w : O (τ.proj y), b i = KaehlerDifferential.D K E
      (fromStalk β (τ.proj y) w) := by
    obtain ⟨_,⟨w,rfl⟩,he⟩ := hb.2 i
    exact ⟨w,he⟩
  choose w hw using h
  let a₀ := fromStalk β (τ.proj y) ∘ w
  have he : (fun i => fromStalk σ y (τ.proj.stalkMap y (w i))) = algebraMap E Ω ∘ a₀ := by
    funext i
    exact (τ.stalk_proj hβ hσ y _).trans (IsScalarTower.algebraMap_apply E (RingOf E f.s l) Ω _).symm
  have ht₀ (i) : ∃ r : (O y)ˣ, torusIn E Ω l i = fromStalk σ y r := ⟨t i,congrFun ht' i⟩
  have ha₀ := ((setup.line V.X).ideal V.D).1 y |>.mp hy
  rw [ha,Ideal.span_singleton_eq_top] at ha₀
  have hv₀ (i) : Infinity (fromStalk σ y).range (algebraMap E Ω (u i))
      (algebraMap E Ω (v i)) := by
    rw [IsScalarTower.algebraMap_eq E (RingOf E f.s l) Ω]
    exact τ.infinity hβ hσ y (hv i)
  let _ := (fromStalk σ y).toAlgebra
  have := fraction_stalk σ y
  have hi : Function.Injective (fromStalk σ y) := IsFractionRing.injective _ _
  obtain ⟨j,hj⟩ := productJacobian_regular hd
    (w := fun i => fromStalk σ y (τ.proj.stalkMap y (w i)))
    (t := fun i => fromStalk σ y (t i)) (Z := fromStalk σ y ∘ z)
    (fun i => ⟨_,rfl⟩) (fun i => ⟨_,rfl⟩) (fun i => ⟨_,rfl⟩)
  refine ⟨j,⟨hg.1,hb,d,w,t,z,hd,hw,ht,hz,hj⟩,?_⟩
  rw [map_mul,hj,he,← ht',← hz',hr]
  exact volume_factored hi b (w := a₀) hw d u v p _ _ ht₀ ha₀ hp hv₀

end RPH.ModelHeight.OverBase
