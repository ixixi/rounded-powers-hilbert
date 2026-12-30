module

public import RPH.HeightBoundSequence

@[expose] public section


/-! Choose the pulled-back big bundle and maximum metric before specializing.
The linear bound for the fixed-field inequality is obtained via the
parameter, torus, and affine heights on the same sequence. -/
noncomputable section
open Filter CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.Projection RPH.GenericGerms RPH.GenericIndependence RPH.Parameters
open RPH.GenericBounds RPH.GenericLaurent RPH.Laurent RPH.Series
open scoped Classical
namespace RPH.ModelHeight.OverBase
open HeightBound
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
attribute [local instance] Base.ring Base.alg Base.ft Base.dom Base.integral Base.op

variable {K E Ω I : Type} [Field K] [NumberField K] [Field E] [Field Ω] [Fintype I]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {x : I → E}
    {V : Cover f P ρ η} {B : Base ρ x} (τ : OverBase V B)

local notation "R₀" => RingOf E f.s l
local notation "T" => ChartTarget.space B.X f.s l
local notation "J" => I ⊕ Fin f.s ⊕ Fin l
local notation "π₀" => ChartTarget.coord B.X f.s l

/-- A single realization on the base works for all lift maps, and one
lift works for every fixed projective embedding of the base. -/
def BoundedLifts {H : V.X.Modules} (d : Metric V.π H) : Prop :=
  ∀ (m : ℕ → ℕ) (φ : E →+* Sequences K), StrictMono m →
    (∀ r, φ (ρ r) = emit K (fun _ => r)) → SmallMap m φ →
    ∃ b : ℕ → B.R →ₐ[K] K, B.Realizes φ b ∧
      ∀ (z : ℕ → Fin k → ℤ),
        Sublinear (fun n => f.M*m n+c)
          (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c))) →
      ∀ ψ : Ω →+* Sequences K,
        (∀ v : R₀, ψ (algebraMap R₀ Ω v) = observe f φ P z m v) →
      ∃ y : ℕ → V.R →ₐ[K] K,
        (∀ r, emit K (fun n => y n r) = ψ (V.ι r)) ∧
        (∀ Z : Set V.X, IsClosed Z → Z ≠ Set.univ →
          ∀ᶠ n in atTop, supp (chartPoint V.i V.hi (y n)).val ∉ Z) ∧
        (∀ᶠ n in atTop, (∀ i, y n (V.u i) = ModelHeight.value f P z m n i) ∧
          (chartPoint V.i V.hi (y n)).val ≫ τ.proj = (chartPoint B.i B.hi (b n)).val) ∧
        ∀ (U : Type) [Finite U] (e : B.X ⟶ projectiveSpace U),
          Sublinear m (base B b e) ∧
          (∀ᶠ n in atTop, 0 ≤ d.height (chartPoint V.i V.hi (y n)) ∧
            d.height (chartPoint V.i V.hi (y n)) ≤ (1 + f.s + l : ℝ) * three B b e f P z m n) ∧
          (∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop, three B b e f P z m n ≤ R * m n) ∧
          (∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
            d.total (fun j => chartPoint V.i V.hi (y j)) n ≤ C * m n)

theorem bounded_lifts {H : V.X.Modules} {d : Metric V.π H}
    (hd : ∀ q : V.R →ₐ[K] K, Module.finrank ℚ K * d.height (chartPoint V.i V.hi q) =
      ∑ j, Height.logHeight₁ (q (τ.functions j))) (hs : 0 < f.s) : τ.BoundedLifts d := by
  intro m φ hm hc hφ
  obtain ⟨b,hb⟩ := B.points hc
  refine ⟨b,hb,?_⟩
  intro z he ψ hψ
  obtain ⟨y,hy,hn,hp,_⟩ := τ.projected_points hb hφ z hψ
  exact ⟨y,hy,hn,hp,fun _ _ e =>
    ⟨B.projective_height hb hφ e,τ.height_upper hd hb hφ e hs hm z he hψ hy⟩⟩

variable [Algebra (TorusField E f.s l) Ω]
    [IsScalarTower (RingOf E f.s l) (TorusField E f.s l) Ω]
    [FiniteDimensional (TorusField E f.s l) Ω]

set_option maxHeartbeats 1600000 in
theorem bounded_target_bundle (setup : Setup) (A : Pencil) {n : ℕ} (u : Fin n → E)
    (hu : let _ := ρ.toAlgebra; IsTranscendenceBasis K u)
    (hj : ∀ i, u i ∈ Set.range x)
    (g : V.X ⟶ T) (hb : g ≫ prod.fst = τ.proj)
    (ht : ∀ i, g ≫ π₀ (.inl i) = V.q (.inl (i,true)))
    (hz : ∀ j, V.i ≫ g ≫ π₀ (.inr j) =
      atValue (affineValue V none j) ≫ ProjectiveLine.chart)
    (hpos : 0 < f.s) :
    ∃ (L : (∏ᶜ lines (J)).Modules) (H : V.X.Modules) (_ : IsLine H) (d : Metric V.π H),
      ProductLine A (Pi.π (lines (J))) Finset.univ L ∧ IsLine L ∧
      Nonempty (H ≅ pb g (pb (Pi.lift (f := lines (J)) (target B f.s l)) L)) ∧
      Big V.π H ∧ IntegralGenerators V.i V.hi V.ι d (RingHom.id Ω) ∧
      τ.BoundedLifts d := by
  obtain ⟨L,H,hh,d,hL,hl,he,hbig,hi,hd⟩ := τ.target_bundle_height setup A u hu hj g hb ht hz
  exact ⟨L,H,hh,d,hL,hl,he,hbig,hi,τ.bounded_lifts hd hpos⟩

end RPH.ModelHeight.OverBase
