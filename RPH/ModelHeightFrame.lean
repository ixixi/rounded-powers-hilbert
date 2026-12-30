module

public import RPH.ModelHeightLattice

@[expose] public section


/-! Passage from sections on the integral model to the chart generators.
The vector of their values on complex points uses the original Hermitian
scale. The hypothesis at infinity is uniform on the complex fibre. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.Moving
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {K R E Ω I : Type} [Field K] [NumberField K] [Field E] [Field Ω] [Fintype I]
    [CommRing R] [Algebra K R]
    {X : Scheme.{0}} {π : X ⟶ sp K} {L : X.Modules}

namespace Metric
variable (d : Metric π L) (s : I → Γ(d.m.ext, ⊤))

def complexSections (x : sp ℂ ⟶ X) (i : I) : ℂ :=
  OAI.NumberTheory.Vojta.value d.b (restrictSection d.m (s i)) x (by simp)

def lower (c : ℝ) : Prop :=
  ∀ x : sp ℂ ⟶ X, c ≤ d.H.scale x * ⨆ i : I, ‖d.complexSections s x i‖

omit [NumberField K] [Fintype I] in
theorem lower_at (setup : Setup) {c : ℝ} (h : d.lower s c) (x : Pt π K)
    (w : InfinitePlace K) :
    c ≤ d.H.scale (spMap w.embedding ≫ x.val) * supNorm w.val (d.sections x s) := by
  have hv (i : I) : d.complexSections s (spMap w.embedding ≫ x.val) i =
      w.embedding (d.sections x s i) := by
    obtain ⟨_,hv⟩ := (setup.fibre d.b x.val).natural w.embedding
      (restrictSection d.m (s i)) (by simp)
    exact hv
  have hh := h (spMap w.embedding ≫ x.val)
  simp only [hv,InfinitePlace.norm_embedding_eq] at hh
  exact hh

end Metric

variable (i : sp R ⟶ X) (hi : i ≫ π = spMap (algebraMap K R))
    (ι : R →+* Ω) (d : Metric π L) (j : E →+* Ω)

def IntegralGenerators : Prop :=
  ∃ (I : Type) (_ : Fintype I) (s : I → Γ(d.m.ext, ⊤)) (g : I → R) (c : ℝ),
    0 < c ∧ (∀ y : d.m.Y, ∃ k, Generates d.m.ext (s k) y trivial) ∧ d.lower s c ∧
    (∀ k, ∃ u, j u = ι (g k)) ∧ (∃ k, g k = 1) ∧
    ∀ y : R →ₐ[K] K, ∃ a : K, a ≠ 0 ∧ ∀ k,
      d.sections (chartPoint i hi y) s k = a * y (g k)

theorem integral_generators [AlgebraicGeometry.IsIntegral X] [IsProper π]
    (setup : Setup) (hl : IsLine L) (h : IntegralGenerators i hi ι d j)
    (S : Finset (FinitePlace K)) : ChartGenerators i hi S ι d j := by
  obtain ⟨I,hI,s,g,c,hc,hs,hlow,hu,⟨k,hk⟩,hsec⟩ := h
  choose t ht hg using hsec
  refine ⟨I,hI,g,t,Sum.elim (fun _ => c) (fun _ => 1),?_,hu,?_⟩
  · rintro (_ | _)
    · exact hc
    · exact zero_lt_one
  intro y
  refine ⟨?_,ht y,d.generated_at _ setup hl s hs _ (ht y) _ (hg y) S
    (fun _ => c) (d.lower_at s setup hlow _)⟩
  intro he
  exact one_ne_zero (α := K) (by simpa [hk] using congrFun he k)

end RPH.ModelHeight
