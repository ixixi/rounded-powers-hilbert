module

public import RPH.LogExactRatios

@[expose] public section


/-! Exact multiplicities for the fixed logarithmic top form.
The chosen frame is independent of the place and the pole order. -/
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

def RealizesExactVolume (σ : V.X.functionField ≃+* Ω) (u : Fin n → E)
    (d : Metric V.π (logCanonicalBundle V.π V.D))
    (R : RationalFrame (V := V) (H := logCanonicalBundle V.π V.D)) : Prop :=
  ∀ (y : V.X) (U : RationalFrame (V := V) (H := logCanonicalBundle V.π V.D)), y ∈ U.U →
    ∀ (A : Basis (Slots (Fin n) f.s l) Ω (KaehlerDifferential K Ω)) (δ : O y),
      DifferentialFrame (fromStalk σ y).range A → idealAt V.D y = Ideal.span {δ} →
      ∃ a : (O y)ˣ, R.ratio U d =
        volume A (algebraMap E Ω ∘ u) (torusIn E Ω l) (affineIn E Ω f.s) *
          fromStalk σ y δ * fromStalk σ y ↑a

variable [Algebra (TorusField E f.s l) Ω] [IsScalarTower (RingOf E f.s l) (TorusField E f.s l) Ω]
    [FiniteDimensional (TorusField E f.s l) Ω]

include hσ hρ setup in
set_option maxHeartbeats 900000 in
theorem exact_log_frame (L : ∀ y, LocalData V y) (hj : ∀ y, JEquation σ u y (L y).j) :
    ∃ (d : Metric V.π (logCanonicalBundle V.π V.D))
      (R : RationalFrame (V := V) (H := logCanonicalBundle V.π V.D)), RealizesExactVolume σ u d R := by
  let H := logCanonicalBundle V.π V.D
  have log := (setup.variety V.π).log V.sm
  obtain ⟨hl,he⟩ := log.canonical V.D (log.snc V.D V.snc)
  obtain ⟨C,B,hc,hb,⟨e⟩⟩ := (he H).mpr ⟨Iso.refl _⟩
  obtain ⟨d⟩ := metrics (π := V.π) setup H hl
  let y := supp V.fieldPoint
  obtain ⟨A,δ,p,hA,hδ,_,hj⟩ := hj y
  obtain ⟨b,φ,hφ⟩ := canonical_generators hσ hρ setup hc A
  obtain ⟨ψ,β,hβ,hψ⟩ := cut_generators hσ hb
  obtain ⟨θ⟩ := (setup.line V.X).coords C hc.1
  obtain ⟨κ,hκ⟩ := top_generators hσ d θ e hφ hψ
  let v := formRows (s := f.s) (l := l) K (algebraMap E Ω ∘ u) (torusIn E Ω l) (affineIn E Ω f.s)
  have hv : A.det v ≠ 0 := by
    intro h
    apply (L y).j_ne_zero
    rw [hj,volume_matrix,← Basis.det_apply,h,zero_mul,zero_mul]
  obtain ⟨R,hR⟩ := exact_top hσ setup hl hκ hβ v A δ hA hδ hv
  refine ⟨d,R,fun z U hz A' δ' hA' hδ' => ?_⟩
  rw [volume_matrix,← Basis.det_apply]
  exact hR z U hz A' δ' hA' hδ'

omit [Algebra K E] [IsScalarTower K E Ω] [IsScalarTower E (RingOf E f.s l) Ω]
    [Algebra (TorusField E f.s l) Ω] [IsScalarTower (RingOf E f.s l) (TorusField E f.s l) Ω]
    [FiniteDimensional (TorusField E f.s l) Ω] in
theorem to_volume {d : Metric V.π (logCanonicalBundle V.π V.D)}
    {R : RationalFrame (V := V) (H := logCanonicalBundle V.π V.D)}
    (h : RealizesExactVolume σ u d R) : RealizesVolume σ u d R := by
  intro y U hy A δ hA hδ
  obtain ⟨a,ha⟩ := h y U hy A δ hA hδ
  exact ⟨↑a,ha⟩

end RPH.LogForm
