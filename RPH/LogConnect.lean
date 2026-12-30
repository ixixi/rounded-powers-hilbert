module

public import RPH.LogBounds
public import RPH.ModelHeightInputs

@[expose] public section


/-! Delivery of the logarithmic and polar estimates to the fixed smooth
model. The remaining geometric data are specified before a sequence
of rational points is chosen. -/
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
    (F : ∀ y, LocalData V y) {I H : Type}
    (C : I → Type) [∀ i, CommRing (C i)] [∀ i, Algebra (C i) Ω]
local notation "κ₀" => RingHom.comp (algebraMap (RingOf E f.s l) Ω)
  (algebraMap E (RingOf E f.s l))

/-- Regular coefficients in the selected stalk frames. -/
def coefficient (v : RPH.Place K) (y : V.X) : O y :=
  ((F y).regular v).choose

theorem coefficient_eq (v : RPH.Place K) (y : V.X) :
    (F y).embed (coefficient F v y) =
      (F y).j * (F y).embed (∏ i, (F y).h v i) :=
  ((F y).regular v).choose_spec

/-- Integral frames carrying the four regular equations, and continuous
norms of the same sections over the local points at the exceptional
places. No bound on these norms is included. -/
structure ModelData (w a₁ D q : ∀ i, C i) where
  B : V.X.Modules
  A : V.X.Modules
  H' : V.X.Modules
  hB : IsLine B
  hA : IsLine A
  hH : IsLine H'
  big : Big V.π H'
  d : Metric V.π (logCanonicalBundle V.π V.D)
  b : Metric V.π B
  e : Metric V.π A
  a₀ : Metric V.π H'
  base₀ : IntegralGenerators V.i V.hi V.ι b κ₀
  base₁ : IntegralGenerators V.i V.hi V.ι e κ₀
  ample : IntegralGenerators V.i V.hi V.ι a₀ (RingHom.id Ω)
  S : Finset (FinitePlace K)
  good : Weighted.Admissible f S
  r : (V.R →ₐ[K] K) → K
  s : (V.R →ₐ[K] K) → K
  t : (V.R →ₐ[K] K) → K
  nonzero : ∀ y, r y ≠ 0 ∧ s y ≠ 0 ∧ t y ≠ 0
  spread : ∀ (y : V.R →ₐ[K] K) (v : FinitePlace K), v ∉ S →
    (∀ j, v (y (V.u j)) ≤ 1) →
    ∃ r' s' t', d.Equation (chartPoint V.i V.hi y) (r y) v r' ∧
      b.Equation (chartPoint V.i V.hi y) (s y) v s' ∧
      e.Equation (chartPoint V.i V.hi y) (t y) v t' ∧
      ∃ i, OnModel v (r'*s') t' (y V.ξ) (V.ι V.ξ) (w i) (a₁ i) (D i) (q i)
  Y : Moving.Place S → Type
  [top : ∀ v, TopologicalSpace (Y v)]
  [compact : ∀ v, CompactSpace (Y v)]
  pt : ∀ v, (V.R →ₐ[K] K) → Y v
  center : ∀ v, Y v → V.X
  norm : ∀ v (z : Y v), O (center v z) → ℝ
  continuous : ∀ v, Continuous (fun z =>
    norm v z (coefficient F (chartIndex f S v) (center v z)))
  metric : ∀ v y,
    let x := center v (pt v y)
    let j := chartIndex f S v
    ∀ r₀ : O x, (F x).embed r₀ = (F x).j * (F x).embed (∏ i, (F x).h j i) →
    ∃ h : Fin l → K, (∀ i, h i ≠ 0) ∧ norm v (pt v y) r₀ =
      d.normAt (chartPoint V.i V.hi y) (r y) S v * b.normAt (chartPoint V.i V.hi y) (s y) S v *
      ∏ i, infinityNorm (absolute v) (y (translated f P V.u V.tor j i)) (h i)
  aux : ∀ v, Y v → ℝ
  aux_continuous : ∀ v, Continuous (aux v)
  aux_metric : ∀ v y, aux v (pt v y) = e.normAt (chartPoint V.i V.hi y) (t y) S v

variable [∀ i, IsDomain (C i)] [∀ i, IsFractionRing (C i) Ω]

omit [∀ i, IsDomain (C i)] in
theorem model_data_sections (w a₁ D q : ∀ i, C i) (m : ℕ)
    (hq : ∀ i, algebraMap (C i) Ω (q i) =
      V.ι V.ξ * algebraMap (C i) Ω (w i ^ m * a₁ i * D i ^ m))
    (M : ModelData F C w a₁ D q) : V.Sections := by
  let _ := M.top
  have := M.compact
  obtain ⟨m₁,m₂,hpos,h⟩ := model_sections V.i V.hi M.S M.d f P V.u V.tor M.b M.e
    M.r M.s M.t V.ξ m m M.nonzero (by
      intro y v hv hy
      obtain ⟨u,b,t,hu,hb,ht,i,hi⟩ := M.spread y v hv hy
      exact ⟨u,b,t,hu,hb,ht,specialize_pole _ _ _ _ _ _ _ _ _ m hi (hq i)⟩)
    M.Y M.pt (fun v z => M.norm v z (coefficient F (chartIndex f M.S v) (M.center v z)))
    M.aux M.continuous M.aux_continuous
    (fun v y => M.metric v y _ (coefficient_eq F _ _)) M.aux_metric
  exact .mk M.B M.A M.H' M.hB M.hA M.hH M.big M.d M.b M.e M.a₀ M.base₀ M.base₁ M.ample
    M.S M.good M.r M.s M.t m m₁ m₂ hpos h

variable [Fintype I] [∀ i, IsNoetherianRing (C i)] [∀ i, IsIntegrallyClosed (C i)]

theorem sections (e : I → Ω) (D : ∀ i, C i) (A : ∀ i, H → C i)
    (hm : ∀ i (p : Ideal (C i)), p.IsMaximal → ∃ y, SameEquation F (e i) p y)
    (hp : ∀ i (p : Ideal (C i)), p.IsPrime → p.height = 1 → ¬LocalFraction p η →
      D i ∉ p → (∀ b, A i b ∉ p) → ∃ y, SameEquation F (e i) p y ∧ (F y).Adapted)
    (models : ∀ (s : Finset H) (m : ℕ) (w q : ∀ i, C i),
      (∀ i, let g := algebraMap (C i) Ω
            g (w i) = e i ∧ g (q i) = V.ι V.ξ * g (w i ^ m * (∏ b ∈ s, A i b) ^ m * D i ^ m)) →
      Nonempty (ModelData F C w (fun i => (∏ b ∈ s, A i b) ^ m) D q)) : V.Sections := by
  obtain ⟨s,m,w,q,h⟩ := cover_equations F C e D A hm hp
  obtain ⟨M⟩ := models s m w q h
  exact model_data_sections F C _ _ _ _ m (fun i => (h i).2) M

end RPH.LogForm
