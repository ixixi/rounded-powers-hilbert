module

public import RPH.SimplePrimeTwinCost

@[expose] public section


/-! The two global height inequalities control the multiplicity excess
outside a finite set. All errors are sublinear in the observation times. -/
noncomputable section
open Filter CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.Box RPH.Moving RPH.Projection RPH.GenericBounds RPH.GenericGerms RPH.Parameters
open RPH.GenericIndependence RPH.ModelHeight
open scoped Classical
namespace RPH.SimplePrime

theorem height_excess {m : ℕ → ℕ} (hm : StrictMono m) (J A toll : ℕ → ℝ)
    (hA : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, A n ≤ C * m n)
    (hV : ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, ∀ᶠ n in atTop, J n ≤ toll n + ε * A n + D) :
    ∃ u, Sublinear m u ∧ ∀ n, J n ≤ toll n + u n := by
  refine ⟨fun n => max 0 (J n - toll n),?_,fun n =>
    (sub_le_iff_le_add'.mp (le_max_right _ _))⟩
  obtain ⟨C,hC,hA⟩ := hA
  refine tendsto_order.mpr ⟨fun b hb => ?_,fun b hb => ?_⟩
  · exact Eventually.of_forall fun _ => hb.trans_le
      (div_nonneg (le_max_left _ _) (Nat.cast_nonneg _))
  let ε := (b/2)/C
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨D,hD⟩ := hV ε hε
  filter_upwards [hA,hD,hm.tendsto_atTop.eventually (eventually_ge_atTop 1),
    Tendsto.eventually (sublinear_const hm D) (gt_mem_nhds (half_pos hb))] with n hn hd hn' hsmall
  have hp : (0 : ℝ) < m n := by exact_mod_cast hn'
  have ht := (div_lt_iff₀ hp).mp hsmall
  have hu := mul_le_mul_of_nonneg_left hn hε.le
  rw [← mul_assoc, show ε * C = b/2 by exact div_mul_cancel₀ _ hC.ne'] at hu
  exact (div_lt_iff₀ hp).mpr (max_lt (mul_pos hb hp) (by linarith))

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {X : Scheme.{0}} {π : X ⟶ sp K} {L L' B A H : X.Modules}
    (d : Metric π L) (d' : Metric π L') (b : Metric π B) (e : Metric π A) (a₀ : Metric π H)
    (x : ℕ → Pt π K) (S : Finset (FinitePlace K))
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} (f : LocalFrame a K) (P : Split (f.W c) p l)
    (z : ℕ → Fin k → ℤ) (m : ℕ → ℕ) (r r₁ s t : ℕ → K) (u : ℕ → K)

def TwinAtPoints (C : ℕ) (M M' N : Moving.Place S → ℝ) (n : ℕ) : Prop :=
  r n ≠ 0 ∧ r₁ n ≠ 0 ∧ s n ≠ 0 ∧ t n ≠ 0 ∧
  TwinRegularAt d d' b e (x n) (r n) (r₁ n) (s n) (t n) S C (u n) ∧
  (∀ w, d.normAt (x n) (r n) S w * b.normAt (x n) (s n) S w ≤
    M w * infinityFactor S f P z m n w) ∧
  (∀ w, d'.normAt (x n) (r₁ n) S w * b.normAt (x n) (s n) S w ≤
    M' w * infinityFactor S f P z m n w) ∧
  (∀ w, e.normAt (x n) (t n) S w ≤ N w)

variable (b₀ : ℕ → ℤ) [AlgebraicGeometry.IsIntegral X] [IsProper π] (setup : Setup)
    (hl : IsLine L) (hl' : IsLine L') (hb : IsLine B) (ha : IsLine A) (hh : IsLine H)
    (hm : StrictMono m)
    (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c))))
    {φ : E →+* Sequences K} {τ : Ω →+* Sequences K}
    (hs : SmallMap m φ) (hg : ∀ w, Growth m (τ w))
    (h₀ : Generators b x S φ) (h₁ : Generators e x S φ) (h₂ : Generators a₀ x S τ)
    (hv : ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, ∀ᶠ n in atTop,
      d.height (x n) ≤ ε * a₀.height (x n) + D)
    (hv' : ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, ∀ᶠ n in atTop,
      d'.height (x n) ≤ lograd (b₀ n) + ε * a₀.height (x n) + D)
    {C : ℕ} {M M' N : Moving.Place S → ℝ}
    (hM : ∀ w, 0 < M w) (hM' : ∀ w, 0 < M' w)
    (h : ∀ᶠ n in atTop, TwinAtPoints d d' b e x S f P z m r r₁ s t u C M M' N n)
    (hu : ∀ᶠ n in atTop, u n = (b₀ n : K)⁻¹) (hne : ∀ᶠ n in atTop, b₀ n ≠ 0)

include setup hl hl' hb ha hh hm he hs hg h₀ h₁ h₂ hv hv' hM hM' h hu hne in
set_option maxHeartbeats 700000 in
theorem twin_conclusion :
    ∃ u, Sublinear m u ∧ ∀ᶠ n in atTop,
      away S (fun v => -Real.log (v (b₀ n : K))) / (Module.finrank ℚ K : ℝ) ≤
        lograd (b₀ n) + u n := by
  obtain ⟨B₀,hB₀,hB'⟩ := base_bound b x S setup hb hm hs h₀
  obtain ⟨B₁,hB₁,hA'⟩ := base_bound e x S setup ha hm hs h₁
  let J (n) := away S (d.finite (x n) (r n) + b.finite (x n) (s n))
  let A₁ (n) := away S (e.finite (x n) (t n))
  let J' (n) := away S (d'.finite (x n) (r₁ n) + b.finite (x n) (s n))
  have hc : ∀ᶠ n in atTop, 0 ≤ J n ∧ away S (fun v => -Real.log (v (b₀ n : K))) ≤
      J' n + (C * J n + A₁ n) := by
    filter_upwards [h,hu,hne] with n hn hnu hne'
    obtain ⟨hr,hr₁,hs',ht,hu',_⟩ := hn
    rw [hnu] at hu'
    exact twin_local_cost d d' b e _ _ _ _ _ S setup hl hl' hb ha hr hr₁ hs' ht
      (Int.cast_ne_zero.mpr hne') hu'
  have hJ : Sublinear m J := by
    refine outside_sublinear hm J
      (fun n => d.included (x n) (r n) S + b.included (x n) (s n) S)
      (d.total x) B₀ (a₀.total x) (hc.mono fun _ h' => h'.1) ?_ hB₀ ?_
      (ample_bound a₀ x S setup hh hm hg h₂) (total_bound d x a₀ hv)
    · filter_upwards [h,hB'] with n hn hn'
      unfold J
      rw [global_cost d b _ _ _ S setup hl hb hn.1 hn.2.2.1]
      exact add_le_add (le_refl _) hn'
    · have hp := sum_small (f := fun w n =>
          weight w * Real.log (M w) + penalty f P z S m w n)
          (fun w => (sublinear_const hm _).add (penalty_small f P z S hm he w))
      refine ⟨_,hp,?_⟩
      filter_upwards [h] with n hn
      exact effective_lower d b _ _ _ S hn.1 hn.2.2.1 f P z m n M hM hn.2.2.2.2.2.1
  let deg := (Module.finrank ℚ K : ℝ)
  have hdeg : 0 < deg := Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K))
  obtain ⟨loss,hloss,hbound⟩ := height_excess hm (d'.total x) (a₀.total x)
      (fun n => deg * lograd (b₀ n)) (ample_bound a₀ x S setup hh hm hg h₂) (by
    intro ε hε
    obtain ⟨D,hD⟩ := hv' ε hε
    refine ⟨deg * D,?_⟩
    filter_upwards [hD] with n hn
    unfold Metric.total deg
    rw [mul_left_comm ε,← mul_add,← mul_add]
    exact mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _))
  have hp := sum_small (f := fun w n =>
      weight w * Real.log (M' w) + penalty f P z S m w n)
      (fun w => (sublinear_const hm _).add (penalty_small f P z S hm he w))
  let W := ∑ w, weight w * Real.log (N w)
  refine ⟨_,(((((hloss.add hB₀).add hp).add (hJ.const_mul C)).add
    (hB₁.add (sublinear_const hm W))).const_mul deg⁻¹),?_⟩
  filter_upwards [h,hc,hB',hA'] with n hn hn' hn'' hn'''
  obtain ⟨hr,hr₁,hs',ht,_,_,hd,he'⟩ := hn
  have h₃ := global_cost d' b (x n) (r₁ n) (s n) S setup hl' hb hr₁ hs'
  have h₄ := effective_lower d' b _ _ _ S hr₁ hs' f P z m n M' hM' hd
  have h₅ := auxiliary_lower e (x n) (t n) S ht N he'
  have h₆ := e.degree_height (x n) (t n) setup ha ht S
  have h₇ := hbound n
  apply (div_le_iff₀ hdeg).mpr
  rw [add_mul,inv_mul_eq_div,div_mul_cancel₀ _ hdeg.ne']
  unfold A₁ J' at hn'
  unfold Metric.total at hn'' hn''' h₇
  unfold deg W at *
  linarith only [hn'.2,hn'',hn''',h₃,h₄,h₅,h₆,h₇]

end RPH.SimplePrime
