module

public import RPH.PoleStepCost

@[expose] public section


/-! On a corrected chart, the power clearing the pole is itself a
multiple of the pole equation. The boundary contributes a unit. -/
noncomputable section
open Filter Topology NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.ModelHeight RPH.ModelHeight.Fibre RPH.Projection RPH.Laurent RPH.LogForm
open RPH.DivisorOrder RPH.Series
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

namespace Cover
open Pole
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper Family.ft
variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    {σ : V.X.functionField ≃+* Ω}
variable [Algebra K E] [Algebra E Ω] [Algebra K Ω]
    {M : Arithmetic V.π} {F : Family (V.i ≫ M.j) V.ι}
    {L : ∀ y, LocalData V y} {n : ℕ} {e : E} {D : V.Correction M F n e} {m : ℕ}
    {H B : V.X.Modules} (d : Metric V.π H) (b : Metric V.π B)
    (R : RationalFrame (V := V) (H := H)) (S : RationalFrame (V := V) (H := B))
attribute [local instance] PoleChart.inhabited
local notation "valOf" => OAI.NumberTheory.Vojta.value

variable (N : Arithmetic V.π)
local notation "𝓘ξ" => sheaf (V.fieldPoint ≫ N.j) η

set_option maxHeartbeats 1000000 in
theorem CorrectedChart.pole_steps (A : CorrectedChart L σ D m)
    (setup : Setup) (hσ : Compatible V σ) (hd : V.IntegralFamily M D.G D.d)
    (r : V.R) (hr : r ≠ 0) :
    let Z := V.localize r hr
    ∀ y : Z.R →ₐ[K] K,
      let x : Pt V.π K := chartPoint Z.i Z.hi y
      let t := valOf D.d.b (V.fromFamily M D.G D.j) x.val trivial
      ∀ (hu : supp x.val ∈ R.U) (hw : supp x.val ∈ S.U), t ≠ 0 →
      ∀ (v : FinitePlace K) (p : sp (Ov v.maximalIdeal) ⟶ N.Y)
        (hp : N.Extends x v p), CartierAt 𝓘ξ (supp p) → PoleMatch d b R S N A hp →
          Steps d b D.d x (R.value d x hu) (S.value b x hw) t v m (y Z.ξ) (size hp 𝓘ξ) := by
  intro Z y x t hu hw ht v p hp hcart ha
  obtain ⟨u,z,hu',hz',hx,hw',_,hδ,hb⟩ := ha.1 hu hw
  have hline := (setup.line _).pull M.j _ D.G.line
  obtain ⟨t',ht'⟩ := D.d.equation_exists x t setup hline ht v
  refine ⟨u,z,t',hu',hz',ht',hb.trans hw',hd x D.j v t' ht',times_size N hσ r hr y v p hp hcart,?_⟩
  let φ : Γ(V.X,A.P.U) →+* K := scalar (evalAt x.val) A.P.U hx
  have ht'' := V.coefficient_bound M D.G D.d hd _ _ A.A x hx D.j v ht'
  have h₂ : v (φ (A.w ^ m * A.A.coeff D.j * A.P.δ ^ m)) ≤ size hp 𝓘ξ := ha.2 hx
  change v (φ A.P.δ) = 1 at hδ
  change v (u*z) ≤ v (φ A.w) at hb
  simp only [map_mul,map_pow,hδ,one_pow,mul_one] at h₂
  exact le_trans (mul_le_mul (pow_le_pow_left₀ (v.val.nonneg _) hb m) ht''
    (v.val.nonneg _) (pow_nonneg (v.val.nonneg _) _)) h₂

end Cover
end RPH.ModelHeight
