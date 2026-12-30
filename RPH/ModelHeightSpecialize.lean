module

public import RPH.ModelHeightApply

@[expose] public section


/-! The denominator estimate on the actual germ of the polar function.
The affine chart and all its geometric data are fixed before the
construction of the generic K-points. -/
noncomputable section
open Filter CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.Box RPH.Moving RPH.Projection RPH.GenericBounds RPH.GenericGerms RPH.Parameters
open RPH.GenericIndependence RPH.GenericLaurent RPH.Laurent RPH.VojtaUse
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {K E Ω R : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    [CommRing R] [Algebra K R] {X T : Scheme.{0}} {π : X ⟶ sp K}
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} (f : LocalFrame a K) (P : Split (f.W c) p l)
    [Algebra (RingOf E f.s l) Ω]
    [Algebra (FractionRing (RingOf E f.s l)) Ω]
    [IsScalarTower (RingOf E f.s l) (FractionRing (RingOf E f.s l)) Ω]
    [FiniteDimensional (FractionRing (RingOf E f.s l)) Ω]
    [Algebra.FiniteType K R] [IsDomain R] [Smooth π] [IsProper π] [AlgebraicGeometry.IsIntegral X]
    [IsProper (terminal.from T)]
local notation "R₀" => RingOf E f.s l
local notation "κ₀" => RingHom.comp (algebraMap R₀ Ω) (algebraMap E R₀)

set_option maxHeartbeats 800000 in
theorem specialize (setup : Setup) (theoremA : Truncated)
    (z : ℕ → Fin k → ℤ) (m : ℕ → ℕ) (hm : StrictMono m)
    (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c))))
    (ρ : K →+* E) (φ : E →+* Sequences K)
    (hφ : ∀ a, φ (ρ a) = emit K (fun _ => a)) (hs : SmallMap m φ)
    (τ : Ω →+* Sequences K)
    (hτ : ∀ y, τ (algebraMap R₀ Ω y) = observe f φ P z m y)
    (i : sp R ⟶ X) [IsOpenImmersion i] (hi : i ≫ π = spMap (algebraMap K R))
    (ι : R →+* Ω) (hι : Function.Injective ι)
    (hc : ∀ a, ι (algebraMap K R a) = κ₀ (ρ a))
    (u : Index f.s l → R) (tor : (Fin f.s → ℤ) → R)
    (hu : ∀ j, ι (u j) = algebraMap R₀ Ω (monomial E f.s l j))
    (ht : ∀ b ∈ f.support, ι (tor b) = algebraMap R₀ Ω (torusMon E l b))
    (q : Index f.s l → (X ⟶ T)) (j : Index f.s l → (sp (Polynomial ℤ) ⟶ T))
    [∀ b, IsOpenImmersion (j b)] (hq : ∀ b, i ≫ q b = atValue (u b) ≫ j b)
    (D : X.IdealSheafData) (hD : HasSimpleNormalCrossings D)
    (hd : (D.support : Set X) = (commonOpen q j)ᶜ)
    (B A H : X.Modules) (hb : IsLine B) (ha : IsLine A) (hh : IsLine H) (hbig : Big π H)
    (d : Metric π (logCanonicalBundle π D)) (b : Metric π B) (e : Metric π A) (a₀ : Metric π H)
    (S : Finset (FinitePlace K)) (hS : Weighted.Admissible f S)
    (h₀ : ChartGenerators i hi S ι b κ₀) (h₁ : ChartGenerators i hi S ι e κ₀)
    (h₂ : ChartGenerators i hi S ι a₀ (RingHom.id Ω))
    (r s t : (R →ₐ[K] K) → K) (ξ : R) (C : ℕ) (M N : Moving.Place S → ℝ)
    (hM : ∀ w, 0 < M w)
    (h : ChartSections i hi S d f P u tor b e r s t ξ C M N) :
    Low S m (τ (ι ξ)) := by
  have hbase (y : E) : τ (κ₀ y) = φ y := by
    rw [RingHom.comp_apply,hτ,observe,eval_constant]
  obtain ⟨x,hx,hn,hv⟩ := affine_points f P z m φ τ hτ ι hι
    (fun a => by rw [hc,hbase,hφ]) u hu
  have ht' : ∀ᶠ n in atTop, ∀ a ∈ f.support, x n (tor a) = atT f (m n) a := by
    refine (eventually_all_finite f.support.finite_toSet).mpr fun w hw => emit_eq.mp ?_
    rw [hx,ht w hw,hτ,observe,eval_torus]
    rfl
  have hv' := bound setup f P z m i hi u x q j hq hv S hS theoremA D hD hd H hh hbig d a₀ hn
  have log := (setup.variety π).log inferInstance
  have hl := (log.canonical D (log.snc D hD)).1
  have hg := (IntegralObservation.costs f P φ hm hs z he τ hτ).1
  rw [← hx ξ]
  exact (conclusion d b e a₀ (fun n => chartPoint i hi (x n)) S f P z m
    (r ∘ x) (s ∘ x) (t ∘ x) (fun n => x n ξ) setup hl hb ha hh hm he hs hg
    (chart_generators i hi S ι b κ₀ φ τ hbase x hx h₀)
    (chart_generators i hi S ι e κ₀ φ τ hbase x hx h₁)
    (chart_generators i hi S ι a₀ (RingHom.id Ω) τ τ (fun _ => rfl) x hx h₂)
    hv' hM (chart_sections i hi S d f P u tor b e r s t ξ C M N h hS x z m hv ht')).2

end RPH.ModelHeight
