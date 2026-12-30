module

public import RPH.ModelHeightPole

@[expose] public section


/-! Three bounds on model heights before dividing by the absolute degree.
The constants in the local generation tests are uniform in the point. -/
noncomputable section
open Filter CategoryTheory AlgebraicGeometry NumberField Height OAI.NumberTheory.Vojta
open RPH.Box RPH.Moving RPH.Projection RPH.GenericBounds RPH.GenericGerms RPH.Parameters
open RPH.GenericIndependence
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {X : Scheme.{0}} {π : X ⟶ sp K} {L : X.Modules}
    (d : Metric π L) (x : ℕ → Pt π K) (S : Finset (FinitePlace K))
    {m : ℕ → ℕ}

def Metric.total (n : ℕ) : ℝ := Module.finrank ℚ K * d.height (x n)

/-- A finite set of generating sections expressed relative to a specified
fibre vector. Normalizing the coordinates by any common rational scalar
is allowed if the vector is changed accordingly. -/
def Generators (φ : E →+* Sequences K) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (g : ℕ → I → K) (t : ℕ → K) (c : Moving.Place S → ℝ),
    (∀ w, 0 < c w) ∧ (∀ i, ∃ u, φ u = emit K (fun n => g n i)) ∧
    ∀ᶠ n in atTop, g n ≠ 0 ∧ t n ≠ 0 ∧ d.GeneratesAt (x n) (t n) S c (g n)

variable [AlgebraicGeometry.IsIntegral X] [IsProper π] (setup : Setup) (hl : IsLine L)
    (hm : StrictMono m)

include setup hl hm in
theorem base_bound {φ : E →+* Sequences K} (hs : SmallMap m φ)
    (h : Generators d x S φ) :
    ∃ b, Sublinear m b ∧ ∀ᶠ n in atTop, d.total x n ≤ b n := by
  obtain ⟨I,hI,g,t,c,hc,hu,hg⟩ := h
  let B := -(∑ w, weight w * Real.log (c w))
  refine ⟨_,(tuple_small hs g hu).add (sublinear_const hm B),?_⟩
  filter_upwards [hg] with n hn
  exact d.generated_height _ _ S setup hl hn.2.1 hc hn.1 hn.2.2

include setup hl hm in
theorem ample_bound {τ : Ω →+* Sequences K} (hs : ∀ u, Growth m (τ u))
    (h : Generators d x S τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, d.total x n ≤ C * m n := by
  obtain ⟨I,hI,g,t,c,hc,hu,hg⟩ := h
  let B := -(∑ w, weight w * Real.log (c w))
  have hh := linear_add (tuple_growth hm hs g hu) (linear_of_small (sublinear_const hm B))
  apply scaled_growth hm hh 1 zero_le_one
  filter_upwards [hg] with n hn
  exact (d.generated_height _ _ S setup hl hn.2.1 hc hn.1 hn.2.2).trans
    (by rw [one_mul]; exact le_add_of_nonneg_left zero_le_one)

omit [AlgebraicGeometry.IsIntegral X] [IsProper π] in
theorem total_bound {A : X.Modules} (a : Metric π A)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ n in atTop,
      d.height (x n) ≤ ε * a.height (x n) + C) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ n in atTop, d.total x n ≤ ε * a.total x n + C := by
  intro ε hε
  obtain ⟨C,hC⟩ := h ε hε
  refine ⟨Module.finrank ℚ K * C,?_⟩
  filter_upwards [hC] with n hn
  unfold Metric.total
  rw [mul_left_comm ε,← mul_add]
  exact mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)

end RPH.ModelHeight
