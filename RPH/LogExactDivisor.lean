module

public import RPH.LogExactComparison

@[expose] public section


/-! The effective ideal sheaves are cut out by the indicated local
coefficients of the fixed log canonical section. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta Module
open RPH.Projection RPH.ModelHeight RPH.Laurent RPH.Series RPH.ModelHeight.Fibre
open RPH.ModelHeight.Cover
open scoped Classical
namespace RPH.LogForm
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    {σ : V.X.functionField ≃+* Ω} (hσ : Compatible V σ)
    [Algebra K E] [Algebra E Ω] [Algebra K Ω] [IsScalarTower K E Ω]
    [IsScalarTower E (RingOf E f.s l) Ω] (hρ : ρ = algebraMap K E)
    (setup : Setup) {n : ℕ} (u : Fin n → E)
    (d : Metric V.π (logCanonicalBundle V.π V.D))
    (R : RationalFrame (V := V) (H := logCanonicalBundle V.π V.D))

def CutsEffective (σ : V.X.functionField ≃+* Ω) (u : Fin n → E)
    (d : Metric V.π (logCanonicalBundle V.π V.D))
    (R : RationalFrame (V := V) (H := logCanonicalBundle V.π V.D))
    (H : ∀ y : V.X, O y) : Prop :=
  ∃ T : V.X.IdealSheafData, IsEffectiveCartier T ∧
    ∀ (y : V.X) (U : RationalFrame (V := V) (H := logCanonicalBundle V.π V.D)), y ∈ U.U →
      ∀ p : Fin n → Ω, (∀ i, Infinity (fromStalk σ y).range (algebraMap E Ω (u i)) (p i)) →
      ∃ a : O y, idealAt T y = Ideal.span {a} ∧
        fromStalk σ y a = R.ratio U d * (∏ i, p i ^ 2) * fromStalk σ y (H y)

omit [IsScalarTower K E Ω] [IsScalarTower E (RingOf E f.s l) Ω] in
theorem cuts_effective (h : RealizesExactVolume σ u d R)
    (L : ∀ y, LocalData V y) (he : ∀ y, (L y).embed = fromStalk σ y)
    (hj : ∀ y, JEquation σ u y (L y).j)
    (H r : ∀ y : V.X, O y)
    (hr : ∀ y, (L y).embed (r y) = (L y).j * (L y).embed (H y))
    (hT : ∃ T : V.X.IdealSheafData, IsEffectiveCartier T ∧
      ∀ y, idealAt T y = Ideal.span {r y}) : CutsEffective σ u d R H := by
  obtain ⟨T,hT,ht⟩ := hT
  refine ⟨T,hT,fun y U hy p hp => ?_⟩
  let g := fromStalk σ y
  let _ := g.toAlgebra
  have := fraction_stalk σ y
  have hi : Function.Injective g := IsFractionRing.injective _ _
  obtain ⟨A,δ,q,hA,hδ,hq,hj⟩ := hj y
  obtain ⟨a,ha⟩ := h y U hy A δ hA hδ
  have hx : Related g (∏ i, p i ^ 2) (∏ i, q i ^ 2) := by
    apply related_prod
    intro i
    rw [pow_two,pow_two]
    have rel := infinity_related hi (hp i) (hq i)
    exact related_mul rel rel
  obtain ⟨b,hb⟩ := hx
  refine ⟨r y * ↑(a*b),?_,?_⟩
  · rw [ht]
    exact Ideal.span_singleton_eq_span_singleton.mpr ⟨a*b,rfl⟩
  have hc := hr y
  rw [he,hj] at hc
  rw [map_mul,hc,Units.val_mul,map_mul,ha,hb]
  unfold g
  ring

variable [Algebra (TorusField E f.s l) Ω] [IsScalarTower (RingOf E f.s l) (TorusField E f.s l) Ω]
    [FiniteDimensional (TorusField E f.s l) Ω]

include hσ hρ setup in
theorem log_divisors (h : RegularFactorial) (hu : IsTranscendenceBasis K u)
    (hU : V.extendsOn (baseValues u Ω)) :
    ∃ (L : ∀ y, LocalData V y)
      (d : Metric V.π (logCanonicalBundle V.π V.D))
      (R : RationalFrame (V := V) (H := logCanonicalBundle V.π V.D)),
      (∀ y, (L y).embed = fromStalk σ y) ∧ (∀ y, JEquation σ u y (L y).j) ∧
      Coherent L ∧ RealizesExactVolume σ u d R ∧
      CutsEffective σ u d R (fun y => ∏ i, (L y).h₀ i) ∧
      ∀ v : RPH.Place K, CutsEffective σ u d R (fun y => ∏ i, (L y).h v i) := by
  obtain ⟨L,he,hj,hc,h₀,hv⟩ := all_effective σ hσ hρ h setup u hu hU
  obtain ⟨d,R,hR⟩ := exact_log_frame hσ hρ setup u L hj
  refine ⟨L,d,R,he,hj,hc,hR,
    cuts_effective u d R hR L he hj _ (zeroCoefficient L) ?_ h₀,
    fun v => cuts_effective u d R hR L he hj _ (coefficient L v) (coefficient_eq L v) (hv v)⟩
  exact fun y => (L y).regular_zero.choose_spec

end RPH.LogForm
