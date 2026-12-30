module

public import RPH.BasePullCorrection

@[expose] public section


/-! One vertical correction for all opens.  The stalk equations use the
powers fixed by the pole calculation, including multiplicities. -/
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
open Cover
variable {M : Arithmetic V.π} {F : Family (V.i ≫ M.j) V.ι}

include τ in
theorem constant_unit (hβ : B.Compatible β) (hσ : Compatible V σ) (y : V.X)
    (z : K) (hz : z ≠ 0) : ∃ w : (O y)ˣ, fromStalk σ y w = κ₀ (ρ z) := by
  let f := (τ.proj.stalkMap y).hom.comp (B.constants (τ.proj y))
  obtain ⟨w,hw⟩ := (isUnit_iff_ne_zero.mpr hz).map f
  refine ⟨w,?_⟩
  rw [hw]
  exact (τ.stalk_proj hβ hσ y _).trans (congrArg κ₀ (Base.constants_eq hβ _ _))

include τ in
theorem correction_equation (hβ : B.Compatible β) (hσ : Compatible V σ)
    {n : ℕ} {e : E} (D : V.Correction M F n e) (y : V.X)
    {U : V.X.Opens} [Nonempty U] (hy : y ∈ U)
    (W : V.Coefficients M D.G U (inField σ U))
    {q : E} (hD : D.G.Clears (fromStalk σ y).range ((κ₀ q)^n))
    (t : O y) (ht : fromStalk σ y t = κ₀ (e * q^n)) :
    Ideal.span {t} = Ideal.span {V.X.presheaf.germ U y hy (W.coeff D.j)} := by
  obtain ⟨u,hu⟩ := W.denominator_unit y hy hD
  obtain ⟨w,hw⟩ := τ.constant_unit hβ hσ y D.z D.nz
  let _ := (fromStalk σ y).toAlgebra
  have := fraction_stalk σ y
  refine Ideal.span_singleton_eq_span_singleton.mpr ⟨u*w,IsFractionRing.injective (O y) Ω ?_⟩
  change fromStalk σ y _ = fromStalk σ y _
  rw [map_mul,Units.val_mul,map_mul,hw,ht,fromStalk_germ σ hy,W.ratio,hu,D.coeff,
    map_mul,map_pow,map_mul]
  ring

variable [Fintype I]

def Vertical (σ : V.X.functionField ≃+* Ω) {n : ℕ} {e : E} (D : V.Correction M F n e) : Prop :=
  ∃ (β : B.X.functionField ≃+* E) (v : B.X → I → E)
      (A : B.X.IdealSheafData) (T : V.X.IdealSheafData),
    B.Compatible β ∧ (∀ y i, Infinity (fromStalk β y).range (x i) (v y i)) ∧
    IsEffectiveCartier A ∧ IsEffectiveCartier T ∧ τ.Pullback A T ∧
    (∀ y, ∃ r, idealAt A y = Ideal.span {r} ∧ fromStalk β y r = e * (∏ i, v y i)^n) ∧
    (Function.Surjective ρ → ∀ y, idealAt A y = ⊤) ∧
    ∀ (U : V.X.Opens) [Nonempty U] (W : V.Coefficients M D.G U (inField σ U)),
      ∀ y (hy : y ∈ U), idealAt T y = Ideal.span {V.X.presheaf.germ U y hy (W.coeff D.j)}

set_option maxHeartbeats 1400000 in
theorem vertical (hσ : Compatible V σ) (setup : Setup)
    (hF : F.Over κ₀) (hx : ∀ i, F.Has (κ₀ (x i)))
    (hc : ∀ (C : Subring Ω) (p : I → Ω), (∀ j, Infinity C (κ₀ (x j)) (p j)) →
      F.Clears C (∏ j, p j)) :
    let _ := ρ.toAlgebra
    ∀ b : BaseForm K x, ∃ D : V.Correction M F b.order (aeval x b.P),
      V.IntegralFamily M D.G D.d ∧ τ.Vertical σ D := by
  intro _ b
  obtain ⟨β,hβ⟩ := B.field_identification
  choose v hv using Base.infinity hβ
  obtain ⟨D,hD,hd⟩ := τ.correction hβ hσ hv setup hF hx hc b
  obtain ⟨A,T,hA,hT,h,ha,ht⟩ :=
    τ.cartier hβ hσ hv b.order b.nz (Base.homogeneous hv rfl hβ b)
  refine ⟨D,hD,β,v,A,T,hβ,hv,hA,hT,h,ha,?_,?_⟩
  · intro hρ y
    obtain ⟨r,hr,he⟩ := ha y
    rw [hr]
    apply Base.point_zero hβ hρ
    rw [he]
    exact mul_ne_zero b.nz (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr
      fun i _ => (Base.pair_mem (hv y i)).2.2))
  intro U _ W y hy
  obtain ⟨t,ht,he⟩ := ht y
  exact ht.trans (τ.correction_equation hβ hσ D y hy W (hd y) t he)

end OverBase
end RPH.ModelHeight
