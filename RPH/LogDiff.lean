module

public import RPH.LogDiffFrame
public import RPH.BasePullLog

@[expose] public section


/-! The exact pair for the old boundary determines the pair for the
enlarged boundary, with unchanged auxiliary metric and rational frame. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.Projection RPH.Laurent RPH.Series RPH.ModelHeight.Fibre RPH.LogForm
open scoped Classical nonZeroDivisors
namespace RPH.ModelHeight.Cover
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    {σ : V.X.functionField ≃+* Ω} {H C B : V.X.Modules} {D : V.X.IdealSheafData}
variable [Algebra K E] [Algebra E Ω] [Algebra K Ω]
    {L : ∀ y, LocalData V y} {b : Metric V.π B} {S : RationalFrame (V := V) (H := B)}
local notation "H₀" => logCanonicalBundle V.π V.D

/-- The two local boundary equations are compared by cross multiplication.
The equation remains meaningful on either boundary. -/
def EnlargedPair (σ : V.X.functionField ≃+* Ω) (D' : V.X.IdealSheafData)
    (d' : Metric V.π (logCanonicalBundle V.π D')) (b : Metric V.π B)
    (R' : RationalFrame (V := V) (H := logCanonicalBundle V.π D'))
    (S : RationalFrame (V := V) (H := B)) (L : ∀ y, LocalData V y) : Prop :=
  ∀ (y : V.X) (U : RationalFrame (V := V) (H := logCanonicalBundle V.π D'))
    (W : RationalFrame (V := V) (H := B)), y ∈ U.U → y ∈ W.U →
    ∀ δ δ' : O y, idealAt V.D y = Ideal.span {δ} → idealAt D' y = Ideal.span {δ'} →
      Related (fromStalk σ y) (R'.ratio U d' * S.ratio W b * fromStalk σ y δ)
        ((L y).j * fromStalk σ y δ')

theorem EnlargedPair.realizes {D' : V.X.IdealSheafData}
    {d' : Metric V.π (logCanonicalBundle V.π D')}
    {R' : RationalFrame (V := V) (H := logCanonicalBundle V.π D')}
    (h : EnlargedPair σ D' d' b R' S L) (setup : Setup)
    (he : ∀ y, (L y).embed = fromStalk σ y) (h' : HasSimpleNormalCrossings D')
    (hd : V.D.support ≤ D'.support) : RealizesJ d' b R' S L := by
  intro y U W hu hw
  obtain ⟨_,_,z,_,_,_,n,i,_,hδ'⟩ := h' y
  let δ := ∏ j, (L y).d j
  let δ' := ∏ j : Fin n, z (i j)
  have hδ : idealAt V.D y = Ideal.span {δ} := (L y).boundary
  obtain ⟨u,hu'⟩ := h y U W hu hw δ δ' hδ hδ'
  obtain ⟨r,hr⟩ := boundary_divides (V := V) setup D' hd y δ δ' hδ hδ'
  let _ := (L y).oa
  have := (L y).frac
  have hi : Function.Injective (fromStalk σ y) := by
    rw [← he]
    exact IsFractionRing.injective _ _
  have hn : fromStalk σ y δ ≠ 0 := (map_ne_zero_iff _ hi).mpr
    (Finset.prod_ne_zero_iff.mpr (fun j _ => ((L y).prime j).ne_zero))
  refine ⟨r * ↑u,mul_right_cancel₀ hn ?_⟩
  rw [hu',hr,he,map_mul,map_mul]
  ring

theorem ExactPair.enlarge {d : Metric V.π H₀} {R : RationalFrame (V := V) (H := H₀)}
    (h : ExactPair d b R S L)
    (setup : Setup) (hσ : Compatible V σ) (he : ∀ y, (L y).embed = fromStalk σ y)
    (hB : IsLine B) (D' : V.X.IdealSheafData) (h' : HasSimpleNormalCrossings D')
    (hd : V.D.support ≤ D'.support) :
    ∃ (d' : Metric V.π (logCanonicalBundle V.π D'))
      (R' : RationalFrame (V := V) (H := logCanonicalBundle V.π D')),
      EnlargedPair σ D' d' b R' S L ∧ Inside d' b R' S := by
  obtain ⟨d',R',hr⟩ := transfer_log_frame setup hσ d R D' h'
  have log := (setup.variety V.π).log V.sm
  have h₀ := (log.canonical V.D (log.snc V.D V.snc)).1
  have h₁ := (log.canonical D' (log.snc D' h')).1
  have hcmp : EnlargedPair σ D' d' b R' S L := by
    intro y U W hu hw δ δ' hδ hδ'
    obtain ⟨T,ht⟩ := local_frame_at V setup h₀ y
    have hold := h y T W ht hw
    rw [he] at hold
    have step := related_mul (hr y T U ht hu δ δ' hδ hδ') (same (fromStalk σ y) (S.ratio W b))
    rw [mul_right_comm,mul_right_comm (R.ratio T d)] at step
    exact related_trans step (related_mul hold (same _ _))
  exact ⟨d',R',hcmp,uniform_bound d' b R' S setup h₁ hB hσ he (hcmp.realizes setup he h' hd)⟩

end RPH.ModelHeight.Cover
