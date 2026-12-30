module

public import RPH.BasePullAggregate
public import RPH.BasePullIdeal
public import RPH.BasePullHeight

@[expose] public section


/-! The base divisors and the actual equations used in the proof of
the pole inequality, related by the canonical pullback of ideal sheaves. -/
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
variable {τ : OverBase V B}

theorem Square.comap {n : ℕ} {u : Fin n → E} {H : V.X.Modules}
    {b : Metric V.π H} {S : RationalFrame (V := V) (H := H)} (hs : τ.Square b S σ u) :
    ∃ (β : B.X.functionField ≃+* E) (p : B.X → Fin n → E) (A : B.X.IdealSheafData),
      B.Compatible β ∧ (∀ y i, Infinity (fromStalk β y).range (u i) (p y i)) ∧
      IsEffectiveCartier A ∧ IsEffectiveCartier (A.comap τ.proj) ∧
      (∀ y, ∃ r, idealAt A y = Ideal.span {r} ∧ fromStalk β y r = ∏ i, (p y i)^2) ∧
      (∀ y, ∀ W : RationalFrame (V := V) (H := H), y ∈ W.U →
        ∃ t, idealAt (A.comap τ.proj) y = Ideal.span {t} ∧ fromStalk σ y t = S.ratio W b) := by
  obtain ⟨β,v,A,D,hβ,hv,hA,hD,h,ha,hd⟩ := hs
  rw [h.eq_comap] at hD hd
  exact ⟨β,v,A,hβ,hv,hA,hD,ha,hd⟩

variable {M : Arithmetic V.π} {F : Family (V.i ≫ M.j) V.ι} [Fintype I]

set_option maxHeartbeats 1000000 in
theorem Vertical.comap [Algebra K E] (hρ : ρ = algebraMap K E)
    (T : Finset (BaseForm K x)) (m : ℕ)
    {D : V.Correction M F (BaseForm.aggregate T m).order (aeval x (BaseForm.aggregate T m).P)}
    (hd : τ.Vertical σ D) :
    ∃ (β : B.X.functionField ≃+* E) (v : B.X → I → E) (A : B.X.IdealSheafData),
      B.Compatible β ∧ (∀ y i, Infinity (fromStalk β y).range (x i) (v y i)) ∧
      IsEffectiveCartier A ∧ IsEffectiveCartier (A.comap τ.proj) ∧
      (Function.Surjective ρ → ∀ y, idealAt A y = ⊤) ∧
      (∀ y, ∃ (r : O y) (t : I → O y), fromStalk β y r = ∏ i, v y i ∧
        (∀ i, fromStalk β y (t i) = fromStalk β y r * x i) ∧
        idealAt A y = Ideal.span {((∏ b ∈ T, BaseForm.localValue (B.constants y)
          t (fun _ => r) b)^m)}) ∧
      ∀ (U : V.X.Opens) [Nonempty U] (W : V.Coefficients M D.G U (inField σ U)),
        ∀ y (hy : y ∈ U), idealAt (A.comap τ.proj) y =
          Ideal.span {V.X.presheaf.germ U y hy (W.coeff D.j)} := by
  obtain ⟨β,v,A,Y,hβ,hv,hA,hY,h,ha,hpt,hw⟩ := hd
  rw [h.eq_comap] at hY hw
  refine ⟨β,v,A,hβ,hv,hA,hY,hpt,?_,hw⟩
  intro y
  let _ := (fromStalk β y).toAlgebra
  have := fraction_stalk β y
  obtain ⟨r,t,hr,ht,he⟩ := Base.aggregate hβ hρ hv T m y
  obtain ⟨z,hz,hz'⟩ := ha y
  refine ⟨r,t,hr,ht,?_⟩
  rw [hz,(show Function.Injective (fromStalk β y) from
    IsFractionRing.injective _ _) (hz'.trans he.symm)]

end OverBase
end RPH.ModelHeight
