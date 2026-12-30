module

public import RPH.BasePull

@[expose] public section


/-! The same finite charts give the pole inequality in every local ring:
the middle factor generates the pullback of one fixed base divisor. -/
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
attribute [local instance] PoleChart.inhabited
variable [Fintype I] [Algebra K E] [Algebra E Ω] [Algebra K Ω]
    [IsScalarTower K E Ω] [IsScalarTower E (RingOf E f.s l) Ω]
    {M : Arithmetic V.π} {F : Family (V.i ≫ M.j) V.ι}
    {L : ∀ y, LocalData V y} {u : I → F.I}

set_option maxHeartbeats 1800000 in
theorem corrected_charts (hu : ∀ j : I, F.w (u j) = algebraMap E Ω (x j))
    (hσ : Compatible V σ) (hρ : ρ = algebraMap K E) (setup : Setup)
    (J : PoleEq M F L σ u x)
    (D : V.Correction M F J.form.order (aeval x J.form.P)) (hd : τ.Vertical σ D) :
    ∃ T : Finset (CorrectedChart L σ D J.m), (∀ y : V.X, ∃ W ∈ T, y ∈ W.P.U) ∧
    ∃ (β : B.X.functionField ≃+* E) (v : B.X → I → E) (A : B.X.IdealSheafData),
      B.Compatible β ∧ (∀ y i, Infinity (fromStalk β y).range (x i) (v y i)) ∧
      IsEffectiveCartier A ∧ IsEffectiveCartier (A.comap τ.proj) ∧
      (Function.Surjective ρ → ∀ y, idealAt A y = ⊤) ∧
      (∀ y, ∃ (r : O y) (t : I → O y), fromStalk β y r = ∏ i, v y i ∧
        (∀ i, fromStalk β y (t i) = fromStalk β y r * x i) ∧
        idealAt A y = Ideal.span {((∏ b ∈ J.s, BaseForm.localValue (B.constants y)
          t (fun _ => r) b)^J.m)}) ∧
      ∀ W ∈ T, ∀ y (hy : y ∈ W.P.U), let g := (V.X.presheaf.germ W.P.U y hy).hom
        (∃ a : (O y)ˣ, fromStalk σ y (g W.w) = (L y).zeroEquation * (L y).embed a) ∧
        idealAt (A.comap τ.proj) y = Ideal.span {g (W.A.coeff D.j)} ∧
        idealAt V.D y = Ideal.span {g W.P.δ} ∧
        fromStalk σ y (g W.q) =
          η * fromStalk σ y (g W.w ^ J.m * g (W.A.coeff D.j) * g W.P.δ ^ J.m) := by
  obtain ⟨T,hT⟩ := Cover.corrected_charts hu hσ hρ setup J D
  obtain ⟨β,v,A,hβ,hv,hA,hP,h₀,ha,h⟩ := Vertical.comap hρ J.s J.m hd
  refine ⟨T,hT,β,v,A,hβ,hv,hA,hP,h₀,ha,?_⟩
  intro W _ y hy g
  refine ⟨?_,h W.P.U W.A y hy,W.P.hd y hy,?_⟩
  · rw [show fromStalk σ y (g W.w) = W.P.e from (fromStalk_germ σ hy W.w).trans W.hw]
    exact W.P.he y hy
  rw [← map_pow,← map_mul,← map_pow,← map_mul]
  exact (fromStalk_germ σ hy W.q).trans
    (W.hq.trans (congrArg (η * ·) (fromStalk_germ σ hy _).symm))

end OverBase
end RPH.ModelHeight
