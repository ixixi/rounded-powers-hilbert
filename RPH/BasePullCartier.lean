module

public import RPH.BasePullStalk

@[expose] public section


/-! A single effective Cartier divisor on the parameter model and its
scheme-theoretic inverse image, specified in every local ring. -/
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

namespace BaseDivisor
variable {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    [IsLocallyNoetherian X] [CompactSpace X] {σ : X.functionField ≃+* E}
    {J : Type} [Fintype J] {u : J → E} {v : X → J → E}

theorem related_power {C : Type} [CommRing C] {g : C →+* E}
    {a b : E} (h : Related g a b) (n : ℕ) : Related g (a^n) (b^n) := by
  obtain ⟨r,rfl⟩ := h
  exact ⟨r^n,by rw [mul_pow,Units.val_pow_eq_pow_val,map_pow]⟩

theorem glue (hv : ∀ y j, Infinity (fromStalk σ y).range (u j) (v y j))
    (n : ℕ) {e : E} (he : e ≠ 0) (r : ∀ y : X, O y)
    (hr : ∀ y, fromStalk σ y (r y) = e * (∏ i, v y i)^n) :
    ∃ D : X.IdealSheafData, IsEffectiveCartier D ∧
      ∀ y, idealAt D y = Ideal.span {r y} := by
  have hn (y : X) : fromStalk σ y (r y) ≠ 0 := by
    rw [hr]
    apply mul_ne_zero he
    refine pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
    rcases hv y j with ⟨h,_⟩|⟨h,_⟩
    · rw [h]; exact one_ne_zero
    exact left_ne_zero_of_mul_eq_one h
  refine effective_glue r (fun y => local_effective σ r hn y ?_)
  refine ⟨e * (∏ i, v y i)^n,?_⟩
  filter_upwards [eventually_all.mpr (fun j => infinity_near σ (hv y j))] with z hz
  let _ := (fromStalk σ z).toAlgebra
  have := fraction_stalk σ z
  rw [hr z]
  exact related_mul (same _ _) (related_power
    (related_prod fun j => infinity_related (IsFractionRing.injective (O z) E) (hz j) (hv z j)) n)

end BaseDivisor

variable [NumberField K] {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {η : Ω} {V : Cover f P ρ η}
    {σ : V.X.functionField ≃+* Ω} (τ : OverBase V B)
local notation "κ₀" => RingHom.comp (algebraMap (RingOf E f.s l) Ω)
  (algebraMap E (RingOf E f.s l))

def OverBase.Pullback (A : B.X.IdealSheafData) (D : V.X.IdealSheafData) : Prop :=
  ∀ y, idealAt D y = Ideal.map (τ.proj.stalkMap y).hom (idealAt A (τ.proj y))

namespace OverBase
variable {J : Type} [Fintype J] {u : J → E} {v : B.X → J → E}
    (hβ : B.Compatible β) (hσ : Compatible V σ)
    (hv : ∀ y j, Infinity (fromStalk β y).range (u j) (v y j))

include hβ hσ hv in
theorem cartier (n : ℕ) {e : E} (he : e ≠ 0)
    (hr : ∀ y, e * (∏ i, v y i)^n ∈ (fromStalk β y).range) :
    ∃ (A : B.X.IdealSheafData) (D : V.X.IdealSheafData),
      IsEffectiveCartier A ∧ IsEffectiveCartier D ∧ τ.Pullback A D ∧
      (∀ y, ∃ r, idealAt A y = Ideal.span {r} ∧ fromStalk β y r = e * (∏ i, v y i)^n) ∧
      (∀ y, ∃ t, idealAt D y = Ideal.span {t} ∧
        fromStalk σ y t = κ₀ (e * (∏ i, v (τ.proj y) i)^n)) := by
  have := LocallyOfFiniteType.isLocallyNoetherian B.π
  have := QuasiCompact.compactSpace_of_compactSpace B.π
  have := LocallyOfFiniteType.isLocallyNoetherian V.π
  have := QuasiCompact.compactSpace_of_compactSpace V.π
  choose r hr' using hr
  obtain ⟨A,hA,ha⟩ := BaseDivisor.glue hv n he r hr'
  let t := fun y : V.X => τ.proj.stalkMap y (r (τ.proj y))
  have ht (y : V.X) : fromStalk σ y (t y) = κ₀ (e * (∏ i, v (τ.proj y) i)^n) :=
    (τ.stalk_proj hβ hσ y _).trans (congrArg κ₀ (hr' _))
  have h (y : V.X) (j : J) := τ.infinity hβ hσ y (hv (τ.proj y) j)
  obtain ⟨D,hD,hd⟩ := BaseDivisor.glue (v := fun y i => κ₀ (v (τ.proj y) i)) h n
    ((map_ne_zero κ₀).mpr he) t (fun y => by rw [ht,map_mul,map_pow,map_prod])
  refine ⟨A,D,hA,hD,?_,fun y => ⟨_,ha y,hr' y⟩,fun y => ⟨_,hd y,ht y⟩⟩
  intro y
  rw [hd,ha,Ideal.map_span,Set.image_singleton]

end OverBase
end RPH.ModelHeight
