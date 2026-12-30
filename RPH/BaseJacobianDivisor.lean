module

public import RPH.BaseJacobianForm
public import RPH.BaseJacobianFrames
public import RPH.BasePullSquare

@[expose] public section


/-! The divisor of the fixed parameter volume plus twice the
coordinate poles is effective on the parameter model itself. Its
pullback is effective with the same multiplicities. -/
noncomputable section
open Module Filter Topology CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.LogForm RPH.Projection RPH.Laurent
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Base.ring Base.alg Base.ft Base.dom Base.integral Base.op Base.proper Base.sm
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral Cover.op Cover.proper Cover.sm
variable {K E Ω I : Type} [Field K] [Field E] [Field Ω] {ρ : K →+* E} {x : I → E}
    {B : Base ρ x} {β : B.X.functionField ≃+* E}
    [NumberField K] {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {η : Ω} {V : Cover f P ρ η}
    {σ : V.X.functionField ≃+* Ω} (τ : OverBase V B)

namespace OverBase
local notation "κ₀" => RingHom.comp (algebraMap (RingOf E f.s l) Ω)
  (algebraMap E (RingOf E f.s l))

theorem related_proj (hβ : B.Compatible β) (hσ : Compatible V σ)
    (y : V.X) {r s : E} (h : Related (fromStalk β (τ.proj y)) r s) :
    Related (fromStalk σ y) (κ₀ r) (κ₀ s) := by
  obtain ⟨w,rfl⟩ := h
  refine ⟨Units.map (τ.proj.stalkMap y).hom.toMonoidHom w,?_⟩
  rw [map_mul,← τ.stalk_proj hβ hσ y]
  rfl

variable [Algebra K E] {n : ℕ} {u : Fin n → E} {v : B.X → Fin n → E}
    (hβ : B.Compatible β) (hσ : Compatible V σ) (hρ : ρ = algebraMap K E)
    (hu : IsTranscendenceBasis K u)
    (hv : ∀ y i, Infinity (fromStalk β y).range (u i) (v y i))

include hβ hσ hρ hu hv in
set_option maxHeartbeats 900000 in
theorem corrected_divisor :
    ∃ (A : B.X.IdealSheafData) (D : V.X.IdealSheafData)
      (b : B.X → Basis (Fin n) E (KaehlerDifferential K E)),
      IsEffectiveCartier A ∧ IsEffectiveCartier D ∧ τ.Pullback A D ∧
      (∀ y, DifferentialFrame (fromStalk β y).range (b y)) ∧
      (∀ y, ∃ r, idealAt A y = Ideal.span {r} ∧
        fromStalk β y r = correctedBase (b y) u (v y)) ∧
      ∀ y, ∃ t, idealAt D y = Ideal.span {t} ∧
        fromStalk σ y t = κ₀ (correctedBase (b (τ.proj y)) u (v (τ.proj y))) := by
  have := LocallyOfFiniteType.isLocallyNoetherian B.π
  have := QuasiCompact.compactSpace_of_compactSpace B.π
  have := LocallyOfFiniteType.isLocallyNoetherian V.π
  have := QuasiCompact.compactSpace_of_compactSpace V.π
  choose b hb using Base.frame_at hβ hρ hu
  let e := fun y => correctedBase (b y) u (v y)
  choose r hr using fun y => correctedBase_regular (hb y) (hv y)
  have hn (y : B.X) : fromStalk β y (r y) ≠ 0 := by
    rw [hr]
    exact correctedBase_ne_zero _ hu (hv y)
  have h (y : B.X) : ∀ᶠ z in 𝓝 y, Related (fromStalk β z) (e y) (fromStalk β z (r z)) := by
    filter_upwards [Base.frame_near hβ hρ y (hb y),
      eventually_all.mpr (fun i => infinity_near β (hv y i))] with z h₁ h₂
    let _ := (fromStalk β z).toAlgebra
    have := fraction_stalk β z
    rw [hr]
    exact correctedBase_related (IsFractionRing.injective (O z) E) h₁ (hb z) h₂ (hv z)
  obtain ⟨A,hA,ha⟩ := effective_glue r (fun y => local_effective β r hn y ⟨_,h y⟩)
  let t := fun y : V.X => τ.proj.stalkMap y (r (τ.proj y))
  have ht (y : V.X) : fromStalk σ y (t y) = κ₀ (fromStalk β (τ.proj y) (r (τ.proj y))) :=
    τ.stalk_proj hβ hσ y _
  have hm (y : V.X) : fromStalk σ y (t y) ≠ 0 := by
    rw [ht]
    exact (map_ne_zero κ₀).mpr (hn _)
  have h' (y : V.X) : ∀ᶠ z in 𝓝 y,
      Related (fromStalk σ z) (κ₀ (e (τ.proj y))) (fromStalk σ z (t z)) := by
    filter_upwards [(τ.proj.continuous.continuousAt (x := y)).eventually (h (τ.proj y))]
      with z hz
    rw [ht]
    exact τ.related_proj hβ hσ z hz
  obtain ⟨D,hD,hd⟩ := effective_glue t (fun y => local_effective σ t hm y ⟨_,h' y⟩)
  refine ⟨A,D,b,hA,hD,?_,hb,fun y => ⟨_,ha y,hr y⟩,fun y => ⟨_,hd y,by rw [ht,hr]⟩⟩
  intro y
  rw [hd,ha,Ideal.map_span,Set.image_singleton]

end OverBase
end RPH.ModelHeight
