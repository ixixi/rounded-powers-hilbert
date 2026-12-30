module

public import RPH.ModelHeightExactPair
public import RPH.ModelHeightFinish

@[expose] public section


/-! The same pair of rational sections gives the Cartier ideal at every
place and the bounds for the local norms used in the height estimate. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.ModelHeight RPH.Projection RPH.Laurent RPH.LogForm RPH.Series
open scoped Classical
namespace RPH.ModelHeight.Cover
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c n : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    {σ : V.X.functionField ≃+* Ω}
    [Algebra K E] [Algebra E Ω] [Algebra K Ω]
local notation "κ₀" => RingHom.comp (algebraMap (RingOf E f.s l) Ω)
  (algebraMap E (RingOf E f.s l))
local notation "H₀" => logCanonicalBundle V.π V.D
variable {B : V.X.Modules}

def DivisorOfPair (d : Metric V.π H₀) (b : Metric V.π B)
    (R : RationalFrame (V := V) (H := H₀)) (S : RationalFrame (V := V) (H := B))
    (L : ∀ y, LocalData V y) (q : ∀ y : V.X, O y) : Prop :=
  ∃ T : V.X.IdealSheafData, IsEffectiveCartier T ∧
    ∀ (y : V.X) (U : RationalFrame (V := V) (H := H₀)) (W : RationalFrame (V := V) (H := B)),
      y ∈ U.U → y ∈ W.U → ∃ a : O y, idealAt T y = Ideal.span {a} ∧
      (L y).embed a = R.ratio U d * S.ratio W b * (L y).embed (q y)

theorem divisor_of_exact {d : Metric V.π H₀} {b : Metric V.π B}
    {R : RationalFrame (V := V) (H := H₀)} {S : RationalFrame (V := V) (H := B)}
    {L : ∀ y : V.X, LocalData V y} (h : ExactPair d b R S L)
    (q r : ∀ y : V.X, O y)
    (he : ∀ y, (L y).embed (r y) = (L y).j * (L y).embed (q y))
    (hc : ∃ T : V.X.IdealSheafData, IsEffectiveCartier T ∧
      ∀ y, idealAt T y = Ideal.span {r y}) : DivisorOfPair d b R S L q := by
  obtain ⟨T,hT,hc⟩ := hc
  refine ⟨T,hT,fun y U W hu hw => ?_⟩
  obtain ⟨a,ha⟩ := h y U W hu hw
  refine ⟨r y * ↑a,?_,?_⟩
  · rw [hc]
    exact Ideal.span_singleton_eq_span_singleton.mpr ⟨a,rfl⟩
  rw [map_mul,he,ha]
  ring

variable [IsScalarTower E (RingOf E f.s l) Ω] [IsScalarTower K E Ω]
    [Algebra (TorusField E f.s l) Ω] [IsScalarTower (RingOf E f.s l) (TorusField E f.s l) Ω]
    [FiniteDimensional (TorusField E f.s l) Ω]

set_option maxHeartbeats 1200000 in
theorem logarithmic_model (setup : Setup) (hσ : Compatible V σ) (hρ : ρ = algebraMap K E)
    (hreg : RegularFactorial) (u : Fin n → E) (hu : IsTranscendenceBasis K u)
    (hV : V.extendsOn (baseValues u Ω)) :
    ∃ (L : ∀ y, LocalData V y) (B : V.X.Modules) (_ : IsLine B)
      (d : Metric V.π H₀) (b : Metric V.π B)
      (R : RationalFrame (V := V) (H := H₀)) (S : RationalFrame (V := V) (H := B)),
      (∀ y, (L y).embed = fromStalk σ y) ∧ (∀ y, JEquation σ u y (L y).j) ∧ Coherent L ∧
      V.IntegralNear b κ₀ ∧ ExactPair d b R S L ∧
      DivisorOfPair d b R S L (fun y => ∏ i, (L y).h₀ i) ∧
      (∀ v, DivisorOfPair d b R S L (fun y => ∏ i, (L y).h v i)) ∧
      RegularPair d b R S L ∧ Inside d b R S := by
  obtain ⟨L,he,hj,hl,h₀,hv⟩ := all_effective σ hσ hρ hreg setup u hu hV
  obtain ⟨B,hB,d,b,R,S,hb,h⟩ := exact_pair setup hσ hρ u hV L he hj
  have log := (setup.variety V.π).log V.sm
  have hH := (log.canonical V.D (log.snc V.D V.snc)).1
  have hh := realizes_of_exact h
  refine ⟨L,B,hB,d,b,R,S,he,hj,hl,hb,h,
    divisor_of_exact h _ (zeroCoefficient L) (fun y => (L y).regular_zero.choose_spec) h₀,
    fun v => divisor_of_exact h _ (coefficient L v) (coefficient_eq L v) (hv v),
    RealizesJ.regular d b R S hh setup,uniform_bound d b R S setup hH hB hσ he hh⟩

end RPH.ModelHeight.Cover
