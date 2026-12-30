module

public import RPH.LogDiffTensor

@[expose] public section


/-! Transfer a prescribed rational frame between two log canonical lines
on one smooth proper variety, using the same canonical factor. -/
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

theorem transfer_ratio {A F : Type} [CommRing A] [Field F] {g : A →+* F}
    {t γ γ' x x' δ δ' : F} (r : F) (hγ : γ' ≠ 0) (hx : x ≠ 0) (hx' : x' ≠ 0)
    (h : Related g t (γ * x * δ)) (h' : Related g t (γ' * x' * δ')) :
    Related g (γ * r / γ' / x' * δ) (r / x * δ') := by
  obtain ⟨u,hu⟩ := related_trans (related_symm h) h'
  refine ⟨u,?_⟩
  rw [div_div,div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_eq_div_iff (mul_ne_zero hγ hx') hx]
  linear_combination r * hu

local notation "H₀" => logCanonicalBundle V.π V.D

set_option maxHeartbeats 1100000 in
theorem transfer_log_frame (setup : Setup) (hσ : Compatible V σ)
    (d : Metric V.π H₀) (R : RationalFrame (V := V) (H := H₀))
    (D' : V.X.IdealSheafData) (h' : HasSimpleNormalCrossings D') :
    ∃ (d' : Metric V.π (logCanonicalBundle V.π D'))
      (R' : RationalFrame (V := V) (H := logCanonicalBundle V.π D')),
      ∀ (y : V.X) (U : RationalFrame (V := V) (H := H₀))
        (U' : RationalFrame (V := V) (H := logCanonicalBundle V.π D')),
        y ∈ U.U → y ∈ U'.U → ∀ δ δ' : O y,
        idealAt V.D y = Ideal.span {δ} → idealAt D' y = Ideal.span {δ'} →
        Related (fromStalk σ y) (R'.ratio U' d' * fromStalk σ y δ)
          (R.ratio U d * fromStalk σ y δ') := by
  let H' := logCanonicalBundle V.π D'
  have log := (setup.variety V.π).log V.sm
  obtain ⟨hl,he⟩ := log.canonical V.D (log.snc V.D V.snc)
  obtain ⟨hl',he'⟩ := log.canonical D' (log.snc D' h')
  obtain ⟨C,B,hc,hB,⟨e⟩⟩ := (he H₀).mpr ⟨Iso.refl _⟩
  obtain ⟨_,B',_,hB',_⟩ := (he' H').mpr ⟨Iso.refl _⟩
  obtain ⟨e'⟩ := (he' (tensor C B')).mp ⟨C,B',hc,hB',⟨Iso.refl _⟩⟩
  obtain ⟨c₀⟩ := metrics (π := V.π) setup C hc.1
  obtain ⟨d'⟩ := metrics (π := V.π) setup H' hl'
  obtain ⟨γ,hγ,h⟩ := tensor_frame_scalar setup hσ c₀ d hc.1 hl hB e
  obtain ⟨γ',hγ',h'⟩ := tensor_frame_scalar setup hσ c₀ d' hc.1 hl' hB' e'
  obtain ⟨R',hr⟩ := frame_of_value d' hσ setup hl'
    (div_ne_zero (mul_ne_zero hγ (R.generic_ne d setup)) hγ')
  refine ⟨d',R',?_⟩
  intro y U U' hu hu' δ δ' hδ hδ'
  obtain ⟨T,ht⟩ := local_frame_at V setup hc.1 y
  rw [RationalFrame.ratio,RationalFrame.ratio,hr]
  exact transfer_ratio _ hγ' (U.generic_ne d setup) (U'.generic_ne d' setup)
    (h y T U ht hu δ hδ) (h' y T U' ht hu' δ' hδ')

theorem boundary_divides (setup : Setup) (D' : V.X.IdealSheafData)
    (hd : V.D.support ≤ D'.support) (y : V.X) (δ δ' : O y)
    (hδ : idealAt V.D y = Ideal.span {δ}) (hδ' : idealAt D' y = Ideal.span {δ'}) : δ ∣ δ' := by
  have log := (setup.variety V.π).log V.sm
  have he := (log.divisor V.D (log.snc V.D V.snc)).2.2
  have hin : D' ≤ V.D := by
    conv_rhs => rw [he]
    rw [vanishing,← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal,
      TopologicalSpace.Closeds.closure_le]
    exact hd
  rw [← Ideal.span_singleton_le_span_singleton,← hδ,← hδ']
  exact iSup₂_mono fun U _ => Ideal.map_mono (Scheme.IdealSheafData.le_def.mp hin U)

end RPH.ModelHeight.Cover
