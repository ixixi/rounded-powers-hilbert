module

import all Mathlib.NumberTheory.Height.Basic
public import RPH.ModelHeightOrder
public import RPH.ModelHeightBounds

@[expose] public section


/-! Compute global upper bounds from a tuple of generating sections.
The coordinates of the sections are relative to the given fibre vector.
At good primes the generators can be tested in any integral frame. -/
noncomputable section
open Filter CategoryTheory AlgebraicGeometry NumberField Height OAI.NumberTheory.Vojta
open RPH.Moving
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {K I : Type} [Field K] [NumberField K] [Fintype I]
    {X : Scheme.{0}} {π : X ⟶ sp K} {L : X.Modules}

theorem away_mono (S : Finset (FinitePlace K)) {f g : FinitePlace K → ℝ}
    (hf : Function.HasFiniteSupport f) (hg : Function.HasFiniteSupport g)
    (h : ∀ v ∉ S, f v ≤ g v) : away S f ≤ away S g := by
  let T := S ∪ (hf.toFinset ∪ hg.toFinset)
  have hs : S ⊆ T := Finset.subset_union_left
  have ht : Function.support f ⊆ T := fun _ hv =>
    Finset.mem_union_right _ (Finset.mem_union_left _ (hf.mem_toFinset.mpr hv))
  have hu : Function.support g ⊆ T := fun _ hv =>
    Finset.mem_union_right _ (Finset.mem_union_right _ (hg.mem_toFinset.mpr hv))
  rw [away_sum hs ht,away_sum hs hu]
  exact Finset.sum_le_sum fun v hv => h v (Finset.mem_sdiff.mp hv).2

theorem tuple_support {t : I → K} (ht : t ≠ 0) :
    Function.HasFiniteSupport (fun v : FinitePlace K => Real.log (supNorm v.val t)) := by
  have hm : Function.HasFiniteMulSupport (fun v : FinitePlace K => supNorm v.val t) := by
    change (fun v : AdmissibleAbsValues.nonarchAbsVal (K := K) =>
      ⨆ i, v.val (t i)).HasFiniteMulSupport
    fun_prop (disch := assumption)
  apply hm.subset
  intro v hv h
  exact hv (by simp only [h,Real.log_one])

namespace Metric
variable (d : Metric π L) (x : Pt π K) (a : K) (S : Finset (FinitePlace K))

def normAt : Moving.Place S → ℝ :=
  Sum.elim (fun w => d.H.scale (spMap w.embedding ≫ x.val) * ‖w.embedding a‖)
    (fun v => Real.exp (-d.finite x a v.val))

def term (w : Moving.Place S) : ℝ := -(weight w * Real.log (d.normAt x a S w))

theorem normAt_pos (ha : a ≠ 0) (w : Moving.Place S) : 0 < d.normAt x a S w := by
  cases w with
  | inl w => exact mul_pos (d.H.pos _) (norm_pos_iff.mpr ((map_ne_zero _).mpr ha))
  | inr v => exact Real.exp_pos _

theorem sum_term : (∑ w : Moving.Place S, d.term x a S w) = d.included x a S := by
  rw [Fintype.sum_sum_type,included,add_comm]
  simp only [term,normAt,weight,arch,Sum.elim_inl,Sum.elim_inr,Real.log_exp,one_mul,neg_neg]
  congr 1
  exact Finset.sum_attach S (d.finite x a)

/-- Uniform lower bounds for the maximum norm of the generators at the
exceptional places, and generation over the valuation ring elsewhere. -/
def GeneratesAt (c : Moving.Place S → ℝ) (t : I → K) : Prop :=
  (∀ v ∉ S, ∃ r, d.Equation x a v r ∧ 1 ≤ v r * supNorm v.val t) ∧
  (∀ w, c w ≤ d.normAt x a S w * supNorm (absolute w) t)

variable [AlgebraicGeometry.IsIntegral X] [IsProper π] (setup : Setup) (hL : IsLine L) (ha : a ≠ 0)

include setup hL ha in
theorem generated_height {c : Moving.Place S → ℝ} (hc : ∀ w, 0 < c w)
    {t : I → K} (ht : t ≠ 0) (h : d.GeneratesAt x a S c t) :
    Module.finrank ℚ K * d.height x ≤
      logHeight t - ∑ w, weight w * Real.log (c w) := by
  have ho : away S (d.finite x a) ≤ outside S t := by
    apply away_mono S (d.finite_support x a setup hL ha) (tuple_support ht)
    intro v hv
    obtain ⟨r,hr,hle⟩ := h.1 v hv
    obtain ⟨hr',hr''⟩ := d.equation_log x a setup hL ha v hr
    rw [hr'']
    have hb := Real.log_nonneg hle
    rw [Real.log_mul hr'.ne' (Moving.norm_pos ht v.val).ne'] at hb
    linarith
  have hi : d.included x a S ≤
      localSum S (fun v => Real.log (supNorm v t)) - ∑ w, weight w * Real.log (c w) := by
    rw [← sum_term,localSum_eq,← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have hw : 0 ≤ weight w := by
      cases w with
      | inl _ => exact Nat.cast_nonneg _
      | inr _ => exact zero_le_one
    have hb := Real.log_le_log (hc w) (h.2 w)
    rw [Real.log_mul (d.normAt_pos x a S ha w).ne' (Moving.norm_pos ht _).ne'] at hb
    unfold term
    linarith [mul_le_mul_of_nonneg_left hb hw]
  rw [← d.degree_height x a setup hL ha S,height_split S ht]
  linarith

end Metric
end RPH.ModelHeight
