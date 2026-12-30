module

public import RPH.ModelHeightGenerators

@[expose] public section


/-! Local inequalities on the integral line models for the logarithmic
canonical bundle and the two auxiliary divisors. All coefficients are
computed in integral frames around the reductions. -/
noncomputable section
open Filter CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.Box RPH.Moving RPH.Projection RPH.GenericBounds
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {K : Type} [Field K] [NumberField K]
    {X : Scheme.{0}} {π : X ⟶ sp K} {L B A : X.Modules}
    (d : Metric π L) (b : Metric π B) (e : Metric π A)
    (x : Pt π K) (r s t : K) (S : Finset (FinitePlace K))

/-- Local data for the pole inequality on the interior. The reduced boundary
has invertible equation there, so any power of it can be omitted. -/
def RegularAt (C : ℕ) (u : K) : Prop :=
  ∀ v ∉ S, ∃ r' s' t', d.Equation x r v r' ∧ b.Equation x s v s' ∧ e.Equation x t v t' ∧
    v (r' * s') ≤ 1 ∧ v t' ≤ 1 ∧ v (u * (r' * s') ^ C * t') ≤ 1

variable [AlgebraicGeometry.IsIntegral X] [IsProper π] (setup : Setup)
    (hl : IsLine L) (hb : IsLine B) (he : IsLine A)
    (hr : r ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0)

include setup hl hb he hr hs ht in
theorem local_cost {C : ℕ} {u : K} (h : RegularAt d b e x r s t S C u) :
    let J := away S (d.finite x r + b.finite x s)
    let A₁ := away S (e.finite x t)
    0 ≤ J ∧ fee S u ≤ C * J + A₁ := by
  have hf := (d.finite_support x r setup hl hr).add (b.finite_support x s setup hb hs)
  have hg := e.finite_support x t setup he ht
  have hh : ∀ v ∉ S, ∃ a y z : K, 0 < v a ∧ v a ≤ 1 ∧ 0 < v y ∧ v y ≤ 1 ∧ v z = 1 ∧
      v (u * a ^ C * y * z ^ 0) ≤ 1 ∧
      (d.finite x r + b.finite x s) v = -Real.log (v a) ∧
      e.finite x t v = -Real.log (v y) := by
    intro v hv
    obtain ⟨r',s',t',hr',hs',ht',hj,ht'',hu⟩ := h v hv
    obtain ⟨hp,hp'⟩ := d.equation_log x r setup hl hr v hr'
    obtain ⟨hq,hq'⟩ := b.equation_log x s setup hb hs v hs'
    obtain ⟨hw,hw'⟩ := e.equation_log x t setup he ht v ht'
    refine ⟨r' * s',t',1,by rw [map_mul]; exact mul_pos hp hq,hj,hw,ht'',map_one v.val,
      by simpa using hu,?_,hw'⟩
    rw [Pi.add_apply,hp',hq',map_mul,Real.log_mul hp.ne' hq.ne',neg_add]
  refine ⟨away_nonneg S hf ?_,pole_fee S u C 0 _ _ hf hg hh⟩
  intro v hv
  obtain ⟨a,_,_,hp,hp',_,_,_,_,hj,_⟩ := hh v hv
  rw [hj]
  exact neg_nonneg.mpr (Real.log_nonpos hp.le hp')

include setup hl hb hr hs in
theorem global_cost :
    away S (d.finite x r + b.finite x s) + (d.included x r S + b.included x s S) =
      Module.finrank ℚ K * d.height x + Module.finrank ℚ K * b.height x := by
  rw [← d.degree_height x r setup hl hr S,← b.degree_height x s setup hb hs S]
  simp only [away,Pi.add_apply,Finset.sum_add_distrib]
  rw [finsum_add_distrib (d.finite_support x r setup hl hr) (b.finite_support x s setup hb hs)]
  ring

theorem weight_nonneg (w : Moving.Place S) : 0 ≤ weight w := by
  cases w with
  | inl _ => exact Nat.cast_nonneg _
  | inr _ => exact zero_le_one

omit [AlgebraicGeometry.IsIntegral X] [IsProper π] in
include ht in
theorem auxiliary_lower (M : Moving.Place S → ℝ)
    (h : ∀ w, e.normAt x t S w ≤ M w) :
    -(∑ w, weight w * Real.log (M w)) ≤ e.included x t S := by
  rw [← e.sum_term,← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun w _ => neg_le_neg (mul_le_mul_of_nonneg_left
    (Real.log_le_log (e.normAt_pos x t S ht w) (h w)) (weight_nonneg S w))

variable {k p l c : ℕ} {a : ℕ → Fin k → ℝ} (f : LocalFrame a K) (P : Split (f.W c) p l)
    (z : ℕ → Fin k → ℤ) (m : ℕ → ℕ) (n : ℕ)

def infinityFactor (w : Moving.Place S) : ℝ :=
  ∏ j : Fin l, max 1 (absolute w (atU f P z (m n) (chartIndex f S w) j))

omit [AlgebraicGeometry.IsIntegral X] [IsProper π] in
include hr hs in
theorem effective_lower (M : Moving.Place S → ℝ) (hM : ∀ w, 0 < M w)
    (h : ∀ w, d.normAt x r S w * b.normAt x s S w ≤ M w * infinityFactor S f P z m n w) :
    -(∑ w, (weight w * Real.log (M w) + penalty f P z S m w n)) ≤
      d.included x r S + b.included x s S := by
  rw [← d.sum_term,← b.sum_term,← Finset.sum_add_distrib,← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  have hp : 0 < infinityFactor S f P z m n w :=
    Finset.prod_pos fun _ _ => zero_lt_one.trans_le (le_max_left _ _)
  have hh := Real.log_le_log
    (mul_pos (d.normAt_pos x r S hr w) (b.normAt_pos x s S hs w)) (h w)
  rw [Real.log_mul (d.normAt_pos x r S hr w).ne' (b.normAt_pos x s S hs w).ne',
    Real.log_mul (hM w).ne' hp.ne',infinityFactor,
    Real.log_prod (fun j _ => (zero_lt_one.trans_le (le_max_left _ _)).ne')] at hh
  simp only [Metric.term,penalty,Real.posLog_eq_log_max_one ((absolute w).nonneg _)]
  linarith [mul_le_mul_of_nonneg_left hh (weight_nonneg S w)]

end RPH.ModelHeight
