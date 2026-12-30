module

public import RPH.BasePullCartier

@[expose] public section


/-! The squared infinity parameters give the actual pullback of A₀.
The same rational frame occurs in the logarithmic comparison. -/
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

theorem Base.point_zero (hβ : B.Compatible β) (h : Function.Surjective ρ)
    (y : B.X) (r : O y) (hr : fromStalk β y r ≠ 0) : Ideal.span {r} = ⊤ := by
  obtain ⟨z,hz⟩ := h ((fromStalk β y r)⁻¹)
  let _ := (fromStalk β y).toAlgebra
  have := fraction_stalk β y
  have he : r * B.constants y z = 1 := by
    apply IsFractionRing.injective (O y) E
    change fromStalk β y _ = fromStalk β y _
    rw [map_mul,Base.constants_eq hβ,hz,mul_inv_cancel₀ hr,map_one]
  exact Ideal.span_singleton_eq_top.mpr (isUnit_of_mul_isUnit_left (he.symm ▸ isUnit_one : IsUnit (r * B.constants y z)))

theorem Base.pair_mem {C : Subring E} {u v : E} (h : Infinity C u v) :
    v ∈ C ∧ v*u ∈ C ∧ v ≠ 0 := by
  rcases h with ⟨rfl,h⟩|⟨he,h⟩
  · exact ⟨C.one_mem,by rw [one_mul]; exact h,one_ne_zero⟩
  exact ⟨h,he.symm ▸ C.one_mem,left_ne_zero_of_mul_eq_one he⟩

variable [NumberField K] {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {η : Ω} {V : Cover f P ρ η}
    {σ : V.X.functionField ≃+* Ω} (τ : OverBase V B)
local notation "κ₀" => RingHom.comp (algebraMap (RingOf E f.s l) Ω)
  (algebraMap E (RingOf E f.s l))

namespace OverBase
open Cover
variable {n : ℕ} {u : Fin n → E} {H : V.X.Modules}
    (b : Metric V.π H) (S : RationalFrame (V := V) (H := H))

def Square (σ : V.X.functionField ≃+* Ω) (u : Fin n → E) : Prop :=
  ∃ (β : B.X.functionField ≃+* E) (p : B.X → Fin n → E)
      (A : B.X.IdealSheafData) (D : V.X.IdealSheafData),
    B.Compatible β ∧ (∀ y i, Infinity (fromStalk β y).range (u i) (p y i)) ∧
    IsEffectiveCartier A ∧ IsEffectiveCartier D ∧ τ.Pullback A D ∧
    (∀ y, ∃ r, idealAt A y = Ideal.span {r} ∧ fromStalk β y r = ∏ i, (p y i)^2) ∧
    (∀ y, ∀ W : RationalFrame (V := V) (H := H), y ∈ W.U →
      ∃ t, idealAt D y = Ideal.span {t} ∧ fromStalk σ y t = S.ratio W b)

variable [Algebra E Ω] [IsScalarTower E (RingOf E f.s l) Ω]

theorem square (hσ : Compatible V σ) (hu : ∀ i, u i ∈ Set.range x)
    (hs : ∀ (y : V.X) (W : RationalFrame (V := V) (H := H)), y ∈ W.U →
        ∀ p : Fin n → Ω, (∀ i, Infinity (fromStalk σ y).range (algebraMap E Ω (u i)) (p i)) →
          ∃ a : (O y)ˣ, S.ratio W b = (∏ i, p i ^ 2) * fromStalk σ y a) :
    τ.Square b S σ u := by
  obtain ⟨β,hβ⟩ := B.field_identification
  have hi (y : B.X) (i) : ∃ v, Infinity (fromStalk β y).range (u i) v := by
    obtain ⟨j,hj⟩ := hu i
    rw [← hj]
    exact Base.infinity hβ y j
  choose v hv using hi
  have hr (y : B.X) : (1 : E) * (∏ i, v y i)^2 ∈ (fromStalk β y).range := by
    rw [one_mul]
    exact Subring.pow_mem _ (Subring.prod_mem _ fun i _ => (Base.pair_mem (hv y i)).1) _
  obtain ⟨A,D,hA,hD,h,h1,h2⟩ := τ.cartier hβ hσ hv 2 one_ne_zero hr
  refine ⟨β,v,A,D,hβ,hv,hA,hD,h,?_,?_⟩
  · intro y
    obtain ⟨r,hr,he⟩ := h1 y
    exact ⟨r,hr,by rw [he,one_mul,Finset.prod_pow]⟩
  intro y W hw
  obtain ⟨t,ht,he⟩ := h2 y
  have hk : κ₀ = algebraMap E Ω := (IsScalarTower.algebraMap_eq E (RingOf E f.s l) Ω).symm
  obtain ⟨w,hw'⟩ := hs y W hw (fun i => κ₀ (v (τ.proj y) i))
    (fun i => by rw [← hk]; exact τ.infinity hβ hσ y (hv _ i))
  refine ⟨t * ↑w,?_,?_⟩
  · rw [ht]
    exact Ideal.span_singleton_eq_span_singleton.mpr ⟨w,rfl⟩
  rw [map_mul,he,one_mul,map_pow,map_prod,hw',Finset.prod_pow]

end OverBase
end RPH.ModelHeight
