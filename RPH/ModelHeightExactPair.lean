module

public import RPH.ModelHeightExactAuxiliary
public import RPH.ModelHeightUniform
public import RPH.LogExactComparison

@[expose] public section


/-! The two rational frames give the prescribed divisor of the logarithmic
form, including the exact multiplicities of the base poles. -/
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

def ExactPair (d : Metric V.π H₀) (b : Metric V.π B)
    (R : RationalFrame (V := V) (H := H₀)) (S : RationalFrame (V := V) (H := B))
    (L : ∀ y, LocalData V y) : Prop :=
  ∀ (y : V.X) (U : RationalFrame (V := V) (H := H₀)) (W : RationalFrame (V := V) (H := B)),
    y ∈ U.U → y ∈ W.U →
    Related (L y).embed (R.ratio U d * S.ratio W b) (L y).j

theorem realizes_of_exact {d : Metric V.π H₀} {b : Metric V.π B}
    {R : RationalFrame (V := V) (H := H₀)} {S : RationalFrame (V := V) (H := B)}
    {L : ∀ y : V.X, LocalData V y}
    (h : ExactPair d b R S L) : RealizesJ d b R S L := by
  intro y U W hu hw
  obtain ⟨z,hz⟩ := h y U W hu hw
  exact ⟨z,hz⟩

theorem paired_of_exact {d : Metric V.π H₀} {b : Metric V.π B}
    {R : RationalFrame (V := V) (H := H₀)} {S : RationalFrame (V := V) (H := B)}
    {L : ∀ y : V.X, LocalData V y}
    (h : ExactPair d b R S L)
    (setup : Setup) (hσ : Compatible V σ) (he : ∀ y, (L y).embed = fromStalk σ y)
    (hB : IsLine B) (hb : V.IntegralNear b κ₀) : Paired L := by
  have log := (setup.variety V.π).log V.sm
  have hH := (log.canonical V.D (log.snc V.D V.snc)).1
  exact ⟨B,hB,d,b,R,S,hb,RealizesJ.regular d b R S (realizes_of_exact h) setup,
    uniform_bound d b R S setup hH hB hσ he (realizes_of_exact h)⟩

variable [IsScalarTower E (RingOf E f.s l) Ω] [IsScalarTower K E Ω]
    [Algebra (TorusField E f.s l) Ω] [IsScalarTower (RingOf E f.s l) (TorusField E f.s l) Ω]
    [FiniteDimensional (TorusField E f.s l) Ω]

set_option maxHeartbeats 1100000 in
theorem exact_pair (setup : Setup) (hσ : Compatible V σ) (hρ : ρ = algebraMap K E)
    (u : Fin n → E) (hV : V.extendsOn (baseValues u Ω))
    (L : ∀ y, LocalData V y) (he : ∀ y, (L y).embed = fromStalk σ y)
    (hj : ∀ y, JEquation σ u y (L y).j) :
    ∃ (B : V.X.Modules) (_ : IsLine B) (d : Metric V.π H₀) (b : Metric V.π B)
      (R : RationalFrame (V := V) (H := H₀)) (S : RationalFrame (V := V) (H := B)),
      V.IntegralNear b κ₀ ∧ ExactPair d b R S L := by
  obtain ⟨d,R,hr⟩ := exact_log_frame hσ hρ setup u L hj
  obtain ⟨B,hB,b,S,hb,hs⟩ := exact_square_frame u hσ setup hV
  refine ⟨B,hB,d,b,R,S,hb,?_⟩
  intro y U W hu hw
  obtain ⟨A,δ,p,hA,hδ,hp,hj'⟩ := hj y
  obtain ⟨r,hr'⟩ := hr y U hu A δ hA hδ
  obtain ⟨s,hs'⟩ := hs y W hw p hp
  refine ⟨r*s,?_⟩
  rw [hr',hs',hj',he,Units.val_mul,map_mul]
  ring

end RPH.ModelHeight.Cover
