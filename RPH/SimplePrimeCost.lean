module

public import RPH.SimplePrimeMatch

@[expose] public section


/-! At an ordinary finite place the old boundary is a unit. The new boundary
occurs exactly once, so the coefficient of its weight stays one. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.ModelHeight RPH.ModelHeight.Fibre RPH.Projection RPH.Laurent RPH.LogForm
open RPH.DivisorOrder RPH.Series
open scoped Classical
open RPH.ModelHeight.Cover
namespace RPH.SimplePrime
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper Family.ft
variable {K E Ω α : Type} [Field K] [NumberField K] [Field E] [Field Ω] [Fintype α]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    [Algebra K E] [Algebra E Ω] [Algebra K Ω]
    {M : Arithmetic V.π} {F : ModelHeight.Family (V.i ≫ M.j) V.ι}
    (L : ∀ y, LocalData V y) (σ : V.X.functionField ≃+* Ω)

attribute [local instance] PoleChart.inhabited

variable {n : ℕ} {e : E} (D : V.Correction M F n e) (m : ℕ)

variable {L σ D m} {Y : Extra V} (A : CorrectedTwin L σ Y D m)
local notation "valOf" => OAI.NumberTheory.Vojta.value

variable (r : V.R) (hr : r ≠ 0)
local notation "Z" => V.localize r hr

theorem CorrectedTwin.cost (hσ : Compatible V σ)
    (hd : V.IntegralFamily M D.G D.d) (y : (Z).R →ₐ[K] K) (v : FinitePlace K)
    (b a t : K) (hx : supp (chartPoint (Z).i (Z).hi y).val ∈ A.P.U)
    (ht : D.d.Equation (chartPoint (Z).i (Z).hi y)
      (valOf D.d.b (V.fromFamily M D.G D.j) (chartPoint (Z).i (Z).hi y).val trivial) v t)
    (h : let φ := scalar (evalAt (chartPoint (Z).i (Z).hi y).val) A.P.U hx
         v (φ A.w) ≤ 1 ∧ v (φ A.q) ≤ 1 ∧ v (φ A.P.δ) = 1 ∧ v b ≤ v (φ A.w) ∧
         v (φ A.δ) ≤ 1 ∧ v a ≤ v (φ A.δ)) :
    v b ≤ 1 ∧ v a ≤ 1 ∧ v t ≤ 1 ∧ v (y (Z).ξ * (a * (b ^ m * t))) ≤ 1 := by
  let x : Pt V.π K := chartPoint (Z).i (Z).hi y
  let φ : Γ(V.X,A.P.U) →+* K := scalar (evalAt x.val) A.P.U hx
  obtain ⟨hw,hq,hδ,hb,hδ₁,ha⟩ := h
  have : Nonempty (↑(show (Z).X.Opens from A.P.U) : Type) := A.P.inhabited
  have he : φ A.q = y (Z).ξ * φ (A.δ * (A.w ^ m * A.A.coeff D.j * A.P.δ ^ m)) :=
    (Z).eval_product σ (compatible_localize r hr hσ) A.P.U _ _ A.hq y hx
  have ht' := V.coefficient_bound M D.G D.d hd _ _ A.A x hx D.j v ht
  refine ⟨hb.trans hw,ha.trans hδ₁,hd x D.j v t ht,?_⟩
  change v (φ A.q) ≤ 1 at hq
  change v (φ A.P.δ) = 1 at hδ
  change v b ≤ v (φ A.w) at hb

  change v a ≤ v (φ A.δ) at ha
  rw [he] at hq
  simp only [map_mul,map_pow,hδ,one_pow,mul_one] at hq
  simp only [map_mul,map_pow]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (v.val.nonneg _)) hq
  refine mul_le_mul ha ?_ (mul_nonneg (pow_nonneg (v.val.nonneg _) _) (v.val.nonneg _))
    (v.val.nonneg _)
  exact mul_le_mul (pow_le_pow_left₀ (v.val.nonneg _) hb m) ht' (v.val.nonneg _)
    (pow_nonneg (v.val.nonneg _) _)

end RPH.SimplePrime
