module

public import RPH.PoleStepMatched
public import RPH.ModelHeightOutside

@[expose] public section


/-! The two local inequalities with a common intermediate norm.
The evaluated rational function may vanish. -/
noncomputable section
open Filter Topology NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.ModelHeight RPH.ModelHeight.Fibre RPH.Projection RPH.Laurent RPH.LogForm
open RPH.DivisorOrder RPH.Series
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

namespace Pole
variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} {π : X ⟶ sp K}
    {L B A : X.Modules} {d : Metric π L} {b : Metric π B} {e : Metric π A}
    {x : Pt π K} {r s t : K} {v : FinitePlace K} {m : ℕ} {u : K} {a : ℝ}

theorem log_chain (v : FinitePlace K) (x e t : K) (m : ℕ) (a : ℝ)
    (he : 0 < v e) (ht : 0 < v t) (h₁ : v x * a ≤ 1) (h₂ : v e ^ m * v t ≤ a)
    (ha : a ≤ 1) :
    0 < a ∧ Real.posLog (v x) ≤ -Real.log a ∧
      -Real.log a ≤ m * (-Real.log (v e)) + (-Real.log (v t)) := by
  have hp := (mul_pos (pow_pos he m) ht).trans_le h₂
  refine ⟨hp,?_,?_⟩
  · have hm : 0 < max 1 (v x) := zero_lt_one.trans_le (le_max_left _ _)
    have hx : max 1 (v x) * a ≤ 1 := by
      rw [max_mul_of_nonneg _ _ hp.le,one_mul]
      exact max_le ha h₁
    have hh := Real.log_nonpos (mul_pos hm hp).le hx
    rw [Real.log_mul hm.ne' hp.ne'] at hh
    rw [Real.posLog_eq_log_max_one (show 0 ≤ v x from v.val.nonneg _)]
    linarith
  · have hh := Real.log_le_log (mul_pos (pow_pos he m) ht) h₂
    rw [Real.log_mul (pow_pos he m).ne' ht.ne',Real.log_pow] at hh
    linarith

/-- On a diagonal specialization the local equation can have positive
order even when the specialized ratio is a unit. -/
theorem strict_at {N : Arithmetic π} {y : sp (Ov v.maximalIdeal) ⟶ N.Y}
    (hy : N.Extends x v y) (I : N.Y.IdealSheafData) (p : O (supp y))
    (hp : idealAt I _ = Ideal.span {p}) (h : v u = 1)
    (h₀ : 0 < v (centreEval hy p)) (h₁ : v (centreEval hy p) < 1) :
    Real.posLog (v u) < -Real.log (size hy I) := by
  rw [size_eq hy I p hp,h,Real.posLog_one]
  exact neg_pos.mpr (Real.log_neg h₀ h₁)

def Steps (d : Metric π L) (b : Metric π B) (e : Metric π A)
    (x : Pt π K) (r s t : K) (v : FinitePlace K) (m : ℕ) (u : K) (a : ℝ) : Prop :=
  ∃ w z t', d.Equation x r v w ∧ b.Equation x s v z ∧ e.Equation x t v t' ∧
    v (w*z) ≤ 1 ∧ v t' ≤ 1 ∧ v u * a ≤ 1 ∧ v (w*z) ^ m * v t' ≤ a

theorem Steps.regular (h : Steps d b e x r s t v m u a) :
    ∃ w z t', d.Equation x r v w ∧ b.Equation x s v z ∧ e.Equation x t v t' ∧
      v (w*z) ≤ 1 ∧ v t' ≤ 1 ∧ v (u * (w*z) ^ m * t') ≤ 1 := by
  obtain ⟨w,z,t',hw,hz,ht,hj,ht',h₁,h₂⟩ := h
  refine ⟨w,z,t',hw,hz,ht,hj,ht',?_⟩
  rw [map_mul,map_mul,map_pow,mul_assoc]
  exact (mul_le_mul_of_nonneg_left h₂ (v.val.nonneg _)).trans h₁

variable [IsProper π] [AlgebraicGeometry.IsIntegral X]

theorem Steps.logs (h : Steps d b e x r s t v m u a)
    (setup : Setup) (hl : IsLine L) (hb : IsLine B) (he : IsLine A)
    (hr : r ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) (ha : a ≤ 1) :
    0 < a ∧ Real.posLog (v u) ≤ -Real.log a ∧
      -Real.log a ≤ m * (d.finite x r v + b.finite x s v) + e.finite x t v := by
  obtain ⟨w,z,t',hw,hz,ht',_,_,h₁,h₂⟩ := h
  obtain ⟨hp,hp'⟩ := d.equation_log x r setup hl hr v hw
  obtain ⟨hq,hq'⟩ := b.equation_log x s setup hb hs v hz
  obtain ⟨hj,hj'⟩ := e.equation_log x t setup he ht v ht'
  have hh := log_chain v u (w*z) t' m a (by rw [map_mul]; exact mul_pos hp hq) hj h₁ h₂ ha
  rw [map_mul,Real.log_mul hp.ne' hq.ne',neg_add,← hp',← hq',← hj'] at hh
  exact hh

end Pole
end RPH.ModelHeight
