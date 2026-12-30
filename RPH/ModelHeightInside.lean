module

public import RPH.ModelHeightOutside

@[expose] public section


/-! At the exceptional places only the logarithmic equation needs
a continuous metric. The arithmetic correction already has norm at most one. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.ModelHeight RPH.ModelHeight.Fibre RPH.Projection RPH.Laurent RPH.LogForm
open RPH.DivisorOrder RPH.Series
open scoped Classical
namespace RPH.ModelHeight.Cover
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper Family.ft
variable {K E Ω α : Type} [Field K] [NumberField K] [Field E] [Field Ω] [Fintype α]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    [Algebra K E] [Algebra E Ω] [Algebra K Ω]
    {M : Arithmetic V.π} {F : Family (V.i ≫ M.j) V.ι}
    (L : ∀ y, LocalData V y) (σ : V.X.functionField ≃+* Ω)

attribute [local instance] PoleChart.inhabited

variable {n : ℕ} {e : E} (D : V.Correction M F n e) (m : ℕ)

variable {L σ D m} (A : CorrectedChart L σ D m)
local notation "valOf" => OAI.NumberTheory.Vojta.value

variable {H B : V.X.Modules} (d : Metric V.π H) (b : Metric V.π B)
    (R : RationalFrame (V := V) (H := H)) (S : RationalFrame (V := V) (H := B))

open RPH.Box RPH.Moving
local notation "κ₀" => RingHom.comp (algebraMap (RingOf E f.s l) Ω)
  (algebraMap E (RingOf E f.s l))

def CompactInside (L : ∀ y, LocalData V y) : Prop :=
  ∀ (U : Finset (FinitePlace K)) (v : Moving.Place U),
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (center : Y → V.X)
        (norm : ∀ z : Y, O (center z) → ℝ),
    Continuous (fun z => norm z (coefficient L (chartIndex f U v) (center z))) ∧
    ∀ (r : V.R) (hr : r ≠ 0),
      let Z := V.localize r hr
      ∀ y : Z.R →ₐ[K] K,
        let x : Pt V.π K := chartPoint Z.i Z.hi y
        ∀ (hu : supp x.val ∈ R.U) (hw : supp x.val ∈ S.U),
          ∃ z : Y, center z = supp x.val ∧
          ∀ t : O (center z), (L (center z)).embed t = (L (center z)).j *
            (L (center z)).embed (∏ i, (L (center z)).h (chartIndex f U v) i) →
          ∃ h : Fin l → K, (∀ i, h i ≠ 0) ∧ norm z t =
            d.normAt x (R.value d x hu) U v * b.normAt x (S.value b x hw) U v *
              ∏ i, infinityNorm (absolute v)
                (y (translated f P Z.u Z.tor (chartIndex f U v) i)) (h i)

def Inside : Prop :=
  ∀ U : Finset (FinitePlace K),
    ∃ C : Moving.Place U → ℝ, (∀ v, 0 < C v) ∧
      ∀ (r : V.R) (hr : r ≠ 0),
        let Z := V.localize r hr
        ∀ y : Z.R →ₐ[K] K,
          let x : Pt V.π K := chartPoint Z.i Z.hi y
          ∀ (hu : supp x.val ∈ R.U) (hw : supp x.val ∈ S.U) (v : Moving.Place U),
            d.normAt x (R.value d x hu) U v * b.normAt x (S.value b x hw) U v ≤
              C v * ∏ i : Fin l, max 1 (absolute v
                (y (translated f P Z.u Z.tor (chartIndex f U v) i)))

theorem inside_bounds (h : CompactInside d b R S L) : Inside d b R S := by
  intro U
  choose Y top compact center norm hc he using h U
  choose C hp hb using fun v => norm_bound (hc v)
  refine ⟨C,hp,?_⟩
  intro r hr Z y x hu hw v
  obtain ⟨z,_,hz⟩ := he v r hr y hu hw
  obtain ⟨g,hg,hz'⟩ := hz _ (coefficient_eq L _ _)
  apply inside_bound _ _ g hg
  rw [← hz']
  exact hb v _

omit [Algebra K E] [Algebra E Ω] [Algebra K Ω] in
set_option maxHeartbeats 900000 in
theorem log_sections {R : RationalFrame (V := V) (H := logCanonicalBundle V.π V.D)}
    (d : Metric V.π (logCanonicalBundle V.π V.D)) (setup : Setup)
    (hB : IsLine B) (hb : V.IntegralNear b κ₀)
    (hin : Inside d b R S) (U : Finset (FinitePlace K)) (hU : Weighted.Admissible f U)
    (hout : Outside d b R S D m U) :
    ∃ (r : V.R) (hr : r ≠ 0), (V.localize r hr).LogSections := by
  obtain ⟨C,hC,hc⟩ := hin U
  obtain ⟨r,hr,h,hb',hd,ht⟩ := V.auxiliary_open D b hb (R.U ⊓ S.U) ⟨R.mem,S.mem⟩
  let Z := V.localize r hr
  let x : (Z.R →ₐ[K] K) → Pt V.π K := chartPoint Z.i Z.hi
  have h₀ (y) : supp (x y).val ∈ R.U ⊓ S.U :=
    h (supp (spMap ((algebraMap K K).comp y.toRingHom)))
  let t y := valOf D.d.b (V.fromFamily M D.G D.j) (x y).val trivial
  have hA := (setup.line _).pull M.j _ D.G.line
  refine ⟨r,hr,.mk B _ hB hA d b D.d hb' hd U hU (fun y => R.value d (x y) (h₀ y).1)
    (fun y => S.value b (x y) (h₀ y).2) t m C (fun _ => 1) hC ?_⟩
  intro y
  exact ⟨R.nonzero d setup _ _, S.nonzero b setup _ _, (ht y).1,
    hout r hr y _ _ (ht y).1,hc r hr y _ _, (ht y).2.2 U⟩

end RPH.ModelHeight.Cover
