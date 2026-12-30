module

public import RPH.LogApply
public import RPH.ModelHeightLogInput

@[expose] public section


/-! The open chart may be shrunk after the polar equations have been
chosen. The integral frames and continuous norms involve just the
logarithmic and the two auxiliary lines. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.Box RPH.Moving RPH.Projection RPH.ModelHeight RPH.Laurent RPH.DivisorOrder
namespace RPH.LogForm
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper

variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω}
    {V : Cover f P ρ η} [Algebra K E] [Algebra E Ω] [Algebra K Ω]
    (F : ∀ y, LocalData V y) {I : Type}
    (r₀ : V.R) (hr₀ : r₀ ≠ 0) (C : I → Type) [∀ i, CommRing (C i)] [∀ i, Algebra (C i) Ω]
local notation "κ₀" => RingHom.comp (algebraMap (RingOf E f.s l) Ω)
  (algebraMap E (RingOf E f.s l))


local notation "W" => (V.localize r₀ hr₀)

/-- Integral frames carrying the four regular equations, and continuous
norms of the same sections over the local points at the exceptional
places. No bound on these norms is included. -/
structure LocalizedModel (w a₁ D q : ∀ i, C i) where
  B : (W).X.Modules
  A : (W).X.Modules
  hB : IsLine B
  hA : IsLine A
  d : Metric (W).π (logCanonicalBundle (W).π (W).D)
  b : Metric (W).π B
  e : Metric (W).π A
  base₀ : IntegralGenerators (W).i (W).hi (W).ι b κ₀
  base₁ : IntegralGenerators (W).i (W).hi (W).ι e κ₀
  S : Finset (FinitePlace K)
  good : Weighted.Admissible f S
  r : ((W).R →ₐ[K] K) → K
  s : ((W).R →ₐ[K] K) → K
  t : ((W).R →ₐ[K] K) → K
  nonzero : ∀ y, r y ≠ 0 ∧ s y ≠ 0 ∧ t y ≠ 0
  spread : ∀ (y : (W).R →ₐ[K] K) (v : FinitePlace K), v ∉ S →
    (∀ j, v (y ((W).u j)) ≤ 1) →
    ∃ r' s' t', d.Equation (chartPoint (W).i (W).hi y) (r y) v r' ∧
      b.Equation (chartPoint (W).i (W).hi y) (s y) v s' ∧
      e.Equation (chartPoint (W).i (W).hi y) (t y) v t' ∧
      ∃ i, OnModel v (r'*s') t' (y (W).ξ) ((W).ι (W).ξ) (w i) (a₁ i) (D i) (q i)
  Y : Moving.Place S → Type
  [top : ∀ v, TopologicalSpace (Y v)]
  [compact : ∀ v, CompactSpace (Y v)]
  pt : ∀ v, ((W).R →ₐ[K] K) → Y v
  center : ∀ v, Y v → (W).X
  norm : ∀ v (z : Y v), O (center v z) → ℝ
  continuous : ∀ v, Continuous (fun z =>
    norm v z (coefficient F (chartIndex f S v) (center v z)))
  metric : ∀ v y,
    let x := center v (pt v y)
    let j := chartIndex f S v
    ∀ z : O x, (F x).embed z = (F x).j * (F x).embed (∏ i, (F x).h j i) →
    ∃ h : Fin l → K, (∀ i, h i ≠ 0) ∧ norm v (pt v y) z =
      d.normAt (chartPoint (W).i (W).hi y) (r y) S v * b.normAt (chartPoint (W).i (W).hi y) (s y) S v *
      ∏ i, infinityNorm (absolute v) (y (translated f P (W).u (W).tor j i)) (h i)
  aux : ∀ v, Y v → ℝ
  aux_continuous : ∀ v, Continuous (aux v)
  aux_metric : ∀ v y, aux v (pt v y) = e.normAt (chartPoint (W).i (W).hi y) (t y) S v

variable [∀ i, IsDomain (C i)] [∀ i, IsFractionRing (C i) Ω]

omit [∀ i, IsDomain (C i)] in
theorem localized_sections (w a₁ D q : ∀ i, C i) (m : ℕ)
    (hq : ∀ i, algebraMap (C i) Ω (q i) =
      (W).ι (W).ξ * algebraMap (C i) Ω (w i ^ m * a₁ i * D i ^ m))
    (M : LocalizedModel F r₀ hr₀ C w a₁ D q) : (W).LogSections := by
  let _ := M.top
  have := M.compact
  obtain ⟨m₁,m₂,hpos,h⟩ := model_sections (W).i (W).hi M.S M.d f P (W).u (W).tor M.b M.e
    M.r M.s M.t (W).ξ m m M.nonzero (by
      intro y v hv hy
      obtain ⟨u,b,t,hu,hb,ht,i,hi⟩ := M.spread y v hv hy
      exact ⟨u,b,t,hu,hb,ht,specialize_pole _ _ _ _ _ _ _ _ _ m hi (hq i)⟩)
    M.Y M.pt (fun v z => M.norm v z (coefficient F (chartIndex f M.S v) (M.center v z)))
    M.aux M.continuous M.aux_continuous
    (fun v y => M.metric v y _ (coefficient_eq F _ _)) M.aux_metric
  exact .mk M.B M.A M.hB M.hA M.d M.b M.e M.base₀ M.base₁
    M.S M.good M.r M.s M.t m m₁ m₂ hpos h

end RPH.LogForm
