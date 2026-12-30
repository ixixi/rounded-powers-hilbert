module

public import RPH.LogMetric

@[expose] public section


/-! From continuous norms of the two regular sections on compact sets
and integral evaluations on the good models to the uniform chart bounds. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.Box RPH.Moving RPH.Projection RPH.ModelHeight
namespace RPH.LogForm
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

theorem norm_bound {Y : Type} [TopologicalSpace Y] [CompactSpace Y] {g : Y → ℝ}
    (h : Continuous g) : ∃ M : ℝ, 0 < M ∧ ∀ y, g y ≤ M := by
  obtain ⟨m,hm⟩ := (isCompact_range h).bddAbove
  exact ⟨max 1 m,zero_lt_one.trans_le (le_max_left ..),
    fun y => (hm (Set.mem_range_self y)).trans (le_max_right ..)⟩

variable {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra K R]
    {X : Scheme.{0}} {π : X ⟶ sp K} {L B A : X.Modules}
    (i : sp R ⟶ X) (hi : i ≫ π = spMap (algebraMap K R))
    (S : Finset (FinitePlace K)) (d : Metric π L)
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} (f : LocalFrame a K) (P : Split (f.W c) p l)
    (u : ModelHeight.Index f.s l → R) (tor : (Fin f.s → ℤ) → R)
    (b : Metric π B) (e : Metric π A)
    (r s t : (R →ₐ[K] K) → K) (ξ : R) (C C' : ℕ)

/-- The regular section for J + H is measured before removing H. On the
good model both H and the reduced boundary have unit equation. -/
theorem model_sections
    (hn : ∀ y, r y ≠ 0 ∧ s y ≠ 0 ∧ t y ≠ 0)
    (ho : ∀ (y : R →ₐ[K] K) (v : FinitePlace K), v ∉ S → (∀ j, v (y (u j)) ≤ 1) →
      ∃ r' s' t', d.Equation (chartPoint i hi y) (r y) v r' ∧
        b.Equation (chartPoint i hi y) (s y) v s' ∧ e.Equation (chartPoint i hi y) (t y) v t' ∧
        IntegralValues v (r' * s') t' (y ξ) C C')
    (Y : Moving.Place S → Type) [∀ w, TopologicalSpace (Y w)] [∀ w, CompactSpace (Y w)]
    (pt : ∀ w, (R →ₐ[K] K) → Y w) (g z : ∀ w, Y w → ℝ)
    (hg : ∀ w, Continuous (g w)) (hz : ∀ w, Continuous (z w))
    (he : ∀ w y, ∃ h : Fin l → K, (∀ j, h j ≠ 0) ∧ g w (pt w y) =
      d.normAt (chartPoint i hi y) (r y) S w * b.normAt (chartPoint i hi y) (s y) S w *
      ∏ j, infinityNorm (absolute w) (y (translated f P u tor (chartIndex f S w) j)) (h j))
    (ha : ∀ w y, z w (pt w y) = e.normAt (chartPoint i hi y) (t y) S w) :
    ∃ M N, (∀ w, 0 < M w) ∧ ChartSections i hi S d f P u tor b e r s t ξ C M N := by
  choose M hm hg' using fun w => norm_bound (hg w)
  choose N _ hz' using fun w => norm_bound (hz w)
  refine ⟨M,N,hm,?_⟩
  intro y
  obtain ⟨hr,hs,ht⟩ := hn y
  refine ⟨hr,hs,ht,?_,?_,?_⟩
  · intro hy v hv
    obtain ⟨r',s',t',hr',hs',ht',hu⟩ := ho y v hv (hy v hv)
    exact ⟨r',s',t',hr',hs',ht',integral_values _ _ _ _ _ _ hu⟩
  · intro w
    obtain ⟨h,hh,hg⟩ := he w y
    apply inside_bound _ _ h hh
    rw [← hg]
    exact hg' w _
  intro w
  rw [← ha]
  exact hz' w _

end RPH.LogForm
