module

public import RPH.ModelHeightConclude

@[expose] public section


/-! Application on a fixed dense affine chart. All geometric tests are
stated for points of the chart, independently of the observation times.
The tuples for the two base twists must come from the parameter field. -/
noncomputable section
open Filter CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.Box RPH.Moving RPH.Projection RPH.GenericBounds RPH.GenericGerms RPH.Parameters
open RPH.GenericIndependence RPH.GenericLaurent RPH.Laurent RPH.VojtaUse
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {K E Ω R : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    [CommRing R] [Algebra K R] {X T : Scheme.{0}} {π : X ⟶ sp K}
    (i : sp R ⟶ X) (hi : i ≫ π = spMap (algebraMap K R))
    (S : Finset (FinitePlace K)) (ι : R →+* Ω)
    {L : X.Modules} (d : Metric π L)

abbrev chartPoint (y : R →ₐ[K] K) := point i hi y K

/-- Coordinates of generating sections on this chart. Their common
trivialization is encoded by the scalar t(y). -/
def ChartGenerators (j : E →+* Ω) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (g : I → R) (t : (R →ₐ[K] K) → K) (c : Moving.Place S → ℝ),
    (∀ w, 0 < c w) ∧ (∀ b, ∃ u, j u = ι (g b)) ∧
    ∀ y : R →ₐ[K] K, (fun b => y (g b)) ≠ 0 ∧ t y ≠ 0 ∧
      d.GeneratesAt (chartPoint i hi y) (t y) S c (fun b => y (g b))

theorem chart_generators (j : E →+* Ω) (φ : E →+* Sequences K) (τ : Ω →+* Sequences K)
    (hφ : ∀ b, τ (j b) = φ b) (x : ℕ → R →ₐ[K] K)
    (hx : ∀ r, emit K (fun n => x n r) = τ (ι r))
    (h : ChartGenerators i hi S ι d j) :
    Generators d (fun n => chartPoint i hi (x n)) S φ := by
  obtain ⟨I,hI,g,t,c,hc,hu,hg⟩ := h
  refine ⟨I,hI,(fun n b => x n (g b)),t ∘ x,c,hc,?_,Eventually.of_forall (fun n => hg _)⟩
  intro b
  obtain ⟨u,h⟩ := hu b
  exact ⟨u,by rw [hx,← hφ,h]⟩

variable {k p l c : ℕ} {a : ℕ → Fin k → ℝ} (f : LocalFrame a K) (P : Split (f.W c) p l)
    (u : Index f.s l → R) (tor : (Fin f.s → ℤ) → R)

def translated (v : RPH.Place K) (j : Fin l) : R :=
  u (.inr j) - ∑ b ∈ f.support, tor b * algebraMap K R
    (f.coeff c v (f.value b) (P.pick j))

theorem translated_value (y : R →ₐ[K] K) (n : ℕ) (z : ℕ → Fin k → ℤ)
    (hu : ∀ j, y (u (.inr j)) = atZ f P z n j)
    (ht : ∀ b ∈ f.support, y (tor b) = atT f n b)
    (v : RPH.Place K) (j : Fin l) :
    y (translated f P u tor v j) = atU f P z n v j := by
  simp only [translated,map_sub,hu,map_sum,map_mul,AlgHom.commutes,
    atU,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact congrArg (_ - ·) (Finset.sum_congr rfl fun b hb => by rw [ht b hb,atT]; rfl)

variable {B A : X.Modules} (b : Metric π B) (e : Metric π A)
    (r s t : (R →ₐ[K] K) → K) (ξ : R) (C : ℕ) (M N : Moving.Place S → ℝ)

/-- Fixed sections on the chart. The regularity test away from S is
required only at points over the integral interior of the target. -/
def ChartSections : Prop :=
  ∀ y : R →ₐ[K] K, r y ≠ 0 ∧ s y ≠ 0 ∧ t y ≠ 0 ∧
    ((∀ v ∉ S, ∀ j, v (y (u j)) ≤ 1) →
      RegularAt d b e (chartPoint i hi y) (r y) (s y) (t y) S C (y ξ)) ∧
    (∀ w, d.normAt (chartPoint i hi y) (r y) S w * b.normAt (chartPoint i hi y) (s y) S w ≤
      M w * ∏ j : Fin l, max 1 (absolute w (y (translated f P u tor (chartIndex f S w) j)))) ∧
    (∀ w, e.normAt (chartPoint i hi y) (t y) S w ≤ N w)

theorem chart_sections (h : ChartSections i hi S d f P u tor b e r s t ξ C M N)
    (hS : Weighted.Admissible f S)
    (x : ℕ → R →ₐ[K] K) (z : ℕ → Fin k → ℤ) (m : ℕ → ℕ)
    (hu : ∀ᶠ n in atTop, ∀ j, x n (u j) = value f P z m n j)
    (ht : ∀ᶠ n in atTop, ∀ a ∈ f.support, x n (tor a) = atT f (m n) a) :
    ∀ᶠ n in atTop, AtPoints d b e (fun n => chartPoint i hi (x n)) S f P z m
      (r ∘ x) (s ∘ x) (t ∘ x) (fun n => x n ξ) C M N n := by
  filter_upwards [hu,ht] with n hn hn'
  obtain ⟨hr,hs,ht',hreg,hb,he⟩ := h (x n)
  refine ⟨hr,hs,ht',hreg ?_,?_,he⟩
  · intro v hv j
    rw [hn j]
    cases j with
    | inl j =>
      change v.val (f.value (direction j) ^ m n) ≤ 1
      rw [map_pow,hS _ hv,one_pow]
    | inr j =>
      have hna : IsNonarchimedean v.val := fun i j => v.add_le i j
      exact hna.apply_intCast_le_one (map_zero_le v.val 1) (map_one v.val) (map_neg_eq_map v.val)
  · intro w
    have htr := translated_value f P u tor (x n) (m n) z (fun j => hn (.inr j)) hn'
    simpa only [Function.comp_apply,htr,infinityFactor] using hb w

end RPH.ModelHeight
