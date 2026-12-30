module

public import RPH.CoefficientTorus
public import RPH.CoefficientSurjective
public import Mathlib.RingTheory.Spectrum.Prime.Topology

@[expose] public section


/-! Geometric points and spectra of the coefficient maps on the
actual complex Laurent torus. -/
noncomputable section
open scoped Classical
open RPH.FreeClosure
namespace RPH.Coefficient
attribute [local instance 2000] chartAlgebra

def FiniteSurjective {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
    (B : Subalgebra k R) : Prop :=
  Module.Finite B R ∧ Function.Surjective (PrimeSpectrum.comap (algebraMap B R))

theorem spectrum {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
    {B : Subalgebra k R} (h : Module.Finite B R) : FiniteSurjective B :=
  ⟨h,Algebra.IsIntegral.comap_surjective _ _⟩

variable {s N : ℕ}

theorem covers (s : ℕ) (hn : 0 < N) (ρ : ℂˣ) :
    FiniteSurjective (Algebra.adjoin ℂ (insert (↑((∏ i : Fin s, Y i ^ N)⁻¹) : A s)
      (Set.range (topE s (powered N (@Y s)))))) ∧
    FiniteSurjective (Algebra.adjoin ℂ (Set.range (topE s (prodVars s N ρ)))) ∧
    FiniteSurjective (Algebra.adjoin ℂ (Set.range (topE s (side N ∘ @Y s)))) :=
  ⟨spectrum (free_finite s hn),spectrum (product_finite s hn ρ),spectrum (pair_finite s hn)⟩

variable {K : Type} [Field K] [Algebra ℂ K] [IsAlgClosed K]

theorem free_points (hn : 0 < N) (v : Fin s → K) :
    (∃ y : Fin s → Kˣ, atUnits y ∘ topE s (powered N (@Y s)) = v) ↔ Target v := by
  rw [← free_image hn]
  apply exists_congr
  intro y
  have h : push (atUnits y) ∘ @Y s = y := funext (atUnits_Y y)
  rw [topE_map,powered_map,h,first_eq_topE]

theorem product_points (hn : 0 < N) (ρ : ℂˣ) (v : Fin s → K) :
    ∃ z : Index s → Kˣ, (∏ i, z i) = cunit K ρ ∧
      atUnits (z ∘ Sum.inl) ∘ topE s (prodVars s N ρ) = v := by
  obtain ⟨y,hp,he⟩ := product_lifts hn (cunit K ρ) v
  refine ⟨complete (cunit K ρ) y,hp,?_⟩
  rw [product_at ρ _ hp,← first_eq_topE]
  exact he

theorem pair_points (hn : 0 < N) (v : Fin s → K) :
    ∃ y : Fin s → Kˣ, atUnits y ∘ topE s (side N ∘ @Y s) = v := by
  obtain ⟨y,hy⟩ := pair_image s hn v
  exact ⟨y,by rw [side_at,← first_eq_topE];exact hy⟩

end RPH.Coefficient
