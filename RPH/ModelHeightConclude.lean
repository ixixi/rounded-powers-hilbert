module

public import RPH.ModelHeightEstimate

@[expose] public section


/-! Combining the local estimates with the fixed-field inequality. The
auxiliary sections may vanish at finitely many points of the sequence. -/
noncomputable section
open Filter CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.Box RPH.Moving RPH.Projection RPH.GenericBounds RPH.GenericGerms RPH.Parameters
open RPH.GenericIndependence
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {X : Scheme.{0}} {π : X ⟶ sp K} {L B A H : X.Modules}
    (d : Metric π L) (b : Metric π B) (e : Metric π A) (a₀ : Metric π H)
    (x : ℕ → Pt π K) (S : Finset (FinitePlace K))
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} (f : LocalFrame a K) (P : Split (f.W c) p l)
    (z : ℕ → Fin k → ℤ) (m : ℕ → ℕ) (r s t : ℕ → K) (u : ℕ → K)

/-- Pointwise regularity and norm bounds. The constant at each of the
finitely many distinguished places is independent of the sequence index. -/
def AtPoints (C : ℕ) (M N : Moving.Place S → ℝ) (n : ℕ) : Prop :=
  r n ≠ 0 ∧ s n ≠ 0 ∧ t n ≠ 0 ∧ RegularAt d b e (x n) (r n) (s n) (t n) S C (u n) ∧
  (∀ w, d.normAt (x n) (r n) S w * b.normAt (x n) (s n) S w ≤
    M w * infinityFactor S f P z m n w) ∧
  (∀ w, e.normAt (x n) (t n) S w ≤ N w)

variable [AlgebraicGeometry.IsIntegral X] [IsProper π] (setup : Setup)
    (hl : IsLine L) (hb : IsLine B) (ha : IsLine A) (hh : IsLine H)
    (hm : StrictMono m)
    (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c))))
    {φ : E →+* Sequences K} {τ : Ω →+* Sequences K}
    (hs : SmallMap m φ) (hg : ∀ w, Growth m (τ w))
    (h₀ : Generators b x S φ) (h₁ : Generators e x S φ) (h₂ : Generators a₀ x S τ)
    (hv : ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, ∀ᶠ n in atTop,
      d.height (x n) ≤ ε * a₀.height (x n) + D)
    {C : ℕ} {M N : Moving.Place S → ℝ}
    (hM : ∀ w, 0 < M w)
    (h : ∀ᶠ n in atTop, AtPoints d b e x S f P z m r s t u C M N n)

include setup hl hb ha hh hm he hs hg h₀ h₁ h₂ hv hM h in
set_option maxHeartbeats 600000 in
theorem conclusion :
    Sublinear m (fun n => away S (d.finite (x n) (r n) + b.finite (x n) (s n))) ∧
    Low S m (emit K u) := by
  obtain ⟨B₀,hB₀,hB'⟩ := base_bound b x S setup hb hm hs h₀
  obtain ⟨B₁,hB₁,hA'⟩ := base_bound e x S setup ha hm hs h₁
  let J (n) := away S (d.finite (x n) (r n) + b.finite (x n) (s n))
  let A₁ (n) := away S (e.finite (x n) (t n))
  have hc : ∀ᶠ n in atTop, 0 ≤ J n ∧ fee S (u n) ≤ C * J n + A₁ n := by
    filter_upwards [h] with n hn
    obtain ⟨hr,hs',ht,hu,_⟩ := hn
    exact local_cost d b e _ _ _ _ S setup hl hb ha hr hs' ht hu
  have hJ : Sublinear m J := by
    refine outside_sublinear hm J
      (fun n => d.included (x n) (r n) S + b.included (x n) (s n) S)
      (d.total x) B₀ (a₀.total x) (hc.mono fun _ h' => h'.1) ?_ hB₀ ?_
      (ample_bound a₀ x S setup hh hm hg h₂) (total_bound d x a₀ hv)
    · filter_upwards [h,hB'] with n hn hn'
      unfold J
      rw [global_cost d b _ _ _ S setup hl hb hn.1 hn.2.1]
      exact add_le_add (le_refl _) hn'
    · have hp := sum_small (f := fun w n =>
          weight w * Real.log (M w) + penalty f P z S m w n)
          (fun w => (sublinear_const hm _).add (penalty_small f P z S hm he w))
      refine ⟨_,hp,?_⟩
      filter_upwards [h] with n hn
      exact effective_lower d b _ _ _ S hn.1 hn.2.1 f P z m n M hM hn.2.2.2.2.1
  refine ⟨hJ,low_of _ ?_⟩
  let W := ∑ w, weight w * Real.log (N w)
  apply pole_sublinear C hJ (hB₁.add (sublinear_const hm W))
    (Eventually.of_forall fun _ => (IntegralCost.fee_le _ _).1)
  filter_upwards [h,hc,hA'] with n hn hn' hn''
  have ha₁ := auxiliary_lower e (x n) (t n) S hn.2.2.1 N hn.2.2.2.2.2
  have ha₂ := e.degree_height (x n) (t n) setup ha hn.2.2.1 S
  refine hn'.2.trans (add_le_add (le_refl _) ?_)
  unfold A₁ W
  unfold Metric.total at hn''
  linarith

end RPH.ModelHeight
