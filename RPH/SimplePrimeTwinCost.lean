module

public import RPH.SimplePrimeRegular
public import RPH.SimplePrimeRadPlaces

@[expose] public section


/-! Simultaneous local equations bound the untruncated cost of the
integer value. The logarithmic form for the larger boundary occurs once. -/
noncomputable section
open Filter CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.ModelHeight RPH.Box RPH.Moving RPH.Projection RPH.GenericBounds
open scoped Classical
namespace RPH.SimplePrime
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {K : Type} [Field K] [NumberField K]

theorem twin_log (v : FinitePlace K) (x a b c : K) (C : ℕ)
    (hx : x ≠ 0) (ha : 0 < v a) (hb : 0 < v b) (hc : 0 < v c)
    (h : v (x⁻¹ * (a * (b ^ C * c))) ≤ 1) :
    -Real.log (v x) ≤ -Real.log (v a) + (C * (-Real.log (v b)) + (-Real.log (v c))) := by
  have hp : 0 < v x := v.val.pos hx
  rw [map_mul,map_inv₀,map_mul,map_mul,map_pow] at h
  have ht := Real.log_nonpos (show 0 ≤ (v x)⁻¹ * (v a * (v b ^ C * v c)) by positivity) h
  rw [Real.log_mul (by positivity) (by positivity),Real.log_inv,
      Real.log_mul ha.ne' (by positivity),Real.log_mul (by positivity) hc.ne',Real.log_pow] at ht
  linarith

variable {X : Scheme.{0}} {π : X ⟶ sp K} {L L' B A : X.Modules}
    (d : Metric π L) (d' : Metric π L') (b : Metric π B) (e : Metric π A)
    (x : Pt π K) (r r₁ s t : K) (S : Finset (FinitePlace K))
    [AlgebraicGeometry.IsIntegral X] [IsProper π] (setup : Setup)
    (hl : IsLine L) (hl' : IsLine L') (hb : IsLine B) (he : IsLine A)
    (hr : r ≠ 0) (hr₁ : r₁ ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0)

include setup hl hl' hb he hr hr₁ hs ht in
theorem twin_local_cost {C : ℕ} {y : K} (hy : y ≠ 0)
    (h : TwinRegularAt d d' b e x r r₁ s t S C y⁻¹) :
    let J := away S (d.finite x r + b.finite x s)
    let J' := away S (d'.finite x r₁ + b.finite x s)
    let A₁ := away S (e.finite x t)
    0 ≤ J ∧ away S (fun v => -Real.log (v y)) ≤ J' + (C * J + A₁) := by
  have hf := (d.finite_support x r setup hl hr).add (b.finite_support x s setup hb hs)
  have hf' := (d'.finite_support x r₁ setup hl' hr₁).add (b.finite_support x s setup hb hs)
  have hg := e.finite_support x t setup he ht
  have hy' := finite_log_support hy
  have hh : ∀ v ∉ S, 0 ≤ (d.finite x r + b.finite x s) v ∧ -Real.log (v y) ≤
      (d'.finite x r₁ + b.finite x s) v +
        (C * (d.finite x r + b.finite x s) v + e.finite x t v) := by
    intro v hv
    obtain ⟨r',r₁',s',t',hr',hr₁',hs',ht',hj,_,_,hu⟩ := h v hv
    obtain ⟨hp,hp'⟩ := d.equation_log x r setup hl hr v hr'
    obtain ⟨hp₁,hp₁'⟩ := d'.equation_log x r₁ setup hl' hr₁ v hr₁'
    obtain ⟨hq,hq'⟩ := b.equation_log x s setup hb hs v hs'
    obtain ⟨hw,hw'⟩ := e.equation_log x t setup he ht v ht'
    have hi : 0 < v (r' * s') := by rw [map_mul]; exact mul_pos hp hq
    have hi₁ : 0 < v (r₁' * s') := by rw [map_mul]; exact mul_pos hp₁ hq
    have hk := twin_log v y _ _ _ C hy hi₁ hi hw hu
    have hn := neg_nonneg.mpr (Real.log_nonpos hi.le hj)
    rw [map_mul,Real.log_mul hp.ne' hq.ne',neg_add] at hn
    rw [map_mul,map_mul,Real.log_mul hp₁.ne' hq.ne',Real.log_mul hp.ne' hq.ne',
      neg_add,neg_add] at hk
    simp only [Pi.add_apply,hp',hp₁',hq',hw']
    exact ⟨hn,hk⟩
  refine ⟨away_nonneg S hf (fun v hv => (hh v hv).1),?_⟩
  let U := S ∪ (hf.toFinset ∪ (hf'.toFinset ∪ (hg.toFinset ∪ hy'.toFinset)))
  have hsU : S ⊆ U := Finset.subset_union_left
  have hx : Function.support (d.finite x r + b.finite x s) ⊆ U := by
    intro v hv
    exact (Finset.mem_union_right _ (Finset.mem_union_left _ (hf.mem_toFinset.mpr hv)))
  have hx' : Function.support (d'.finite x r₁ + b.finite x s) ⊆ U := by
    intro v hv
    exact (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (hf'.mem_toFinset.mpr hv))))
  have htU : Function.support (e.finite x t) ⊆ U := by
    intro v hv
    exact (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (hg.mem_toFinset.mpr hv)))))
  have hyU : Function.support (fun v : FinitePlace K => -Real.log (v y)) ⊆ U := by
    intro v hv
    exact (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (hy'.mem_toFinset.mpr hv)))))
  rw [away_sum hsU hyU,away_sum hsU hx',away_sum hsU hx,away_sum hsU htU,
    Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun v hv => (hh v (Finset.mem_sdiff.mp hv).2).2

end RPH.SimplePrime
