/-
Adapted for RPH from AxiomMath/StableAdams, PiAlgebra.lean, revision 7c47f828a35db6ba4bb49c7835e50ae1480ba35c.
Released under Apache License 2.0 as described in LICENSE-StableAdams.
Selected the factor inclusions and point decomposition, using EvaluationTopology directly.
-/
module

public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology

@[expose] public section

noncomputable section

open Topology

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

open AffPt

variable {ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → Type) [∀ i, CommRing (B i)] [∀ i, Algebra ℂ (B i)]

/-- The inclusion of the points of a factor. -/
def piIncl (i : ι) : AffPt (B i) → AffPt (∀ i, B i) := comap (Pi.evalAlgHom ℂ B i)

omit [Fintype ι] in
lemma point_idem (x : AffPt (∀ i, B i)) (i : ι) : x (Pi.single i 1) = 0 ∨ x (Pi.single i 1) = 1 := by
  have h : x (Pi.single i 1) * x (Pi.single i 1) = x (Pi.single i 1) := by
    rw [← map_mul, ← Pi.single_mul, mul_one]
  have h2 : x (Pi.single i 1) * (x (Pi.single i 1) - 1) = 0 := by rw [mul_sub, mul_one, h, sub_self]
  rcases mul_eq_zero.1 h2 with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.1 h1)

/-- The factor point of a point in the `i`-th piece. -/
def piRestr (x : AffPt (∀ i, B i)) (i : ι) (hx : x (Pi.single i 1) = 1) : AffPt (B i) where
  toFun b := x (Pi.single i b)
  map_one' := hx
  map_mul' a b := by rw [Pi.single_mul, map_mul]
  map_zero' := by rw [Pi.single_zero, map_zero]
  map_add' a b := by rw [Pi.single_add, map_add]
  commutes' c := by
    have : (Pi.single i (algebraMap ℂ (B i) c) : ∀ j, B j) = algebraMap ℂ (∀ j, B j) c * Pi.single i 1 := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    show x (Pi.single i (algebraMap ℂ (B i) c)) = algebraMap ℂ ℂ c
    rw [this, map_mul, hx, mul_one, AlgHom.commutes]

omit [Fintype ι] in
lemma piIncl_piRestr (x : AffPt (∀ i, B i)) (i : ι) (hx : x (Pi.single i 1) = 1) :
    piIncl B i (piRestr B x i hx) = x := by
  refine AlgHom.ext fun b => ?_
  show x (Pi.single i (b i)) = x b
  have h0 : (b - Pi.single i (b i)) * Pi.single i 1 = 0 := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have h1 : x (b - Pi.single i (b i)) = 0 := by
    have := congrArg x h0
    rw [map_mul, hx, mul_one, map_zero] at this
    exact this
  rw [map_sub, sub_eq_zero] at h1
  exact h1.symm

/-- **Every point of a finite product lies in exactly one factor piece.** -/
theorem exists_piIncl (x : AffPt (∀ i, B i)) : ∃ i, ∃ y : AffPt (B i), piIncl B i y = x := by
  have hsum : (∑ i, (Pi.single i 1 : ∀ j, B j)) = 1 := by
    ext j
    simp [Finset.sum_apply]
  have h1 : ∑ i, x (Pi.single i 1) = 1 := by rw [← map_sum, hsum, map_one]
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1 ▸ one_ne_zero : ∑ i, x (Pi.single i 1) ≠ 0)
  have hx : x (Pi.single i 1) = 1 := (point_idem B x i).resolve_left hi
  exact ⟨i, piRestr B x i hx, piIncl_piRestr B x i hx⟩

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
