module

public import RPH.IntegralCost

@[expose] public section


/-! Evaluation of the Laurent ring has linear height and sublinear
denominator cost outside any one fixed set of places containing the
nonunits of the torus basis. -/
noncomputable section
open NumberField Filter Module Height RPH.Moving RPH.Parameters RPH.GenericGerms
open RPH.GenericIndependence RPH.GenericBounds RPH.Box RPH.GenericLaurent RPH.Laurent
open RPH.GenericBox RPH.GenericTranslation RPH.GenericObservations RPH.Projection
open scoped Classical Topology
namespace RPH.ObservedCost
variable {K I : Type} [Field K] [NumberField K] {x y : Sequences K}
  {m : ℕ → ℕ} {S : Finset (FinitePlace K)}

theorem growth_of (u : ℕ → K) (h : linearGrowth m (fun n => logHeight₁ (u n))) :
    Growth m (emit K u) := by
  intro v hv
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [h,emit_eq.mp hv] with n hn he
  rw [he]
  exact hn

theorem growth_mul (hx : Growth m x) (hy : Growth m y) : Growth m (x*y) := by
  obtain ⟨G,hG⟩ := lift_exists K
  rw [← hG x,← hG y,← map_mul]
  apply growth_of
  exact linear_mono (linear_add (hx _ (hG _)) (hy _ (hG _))) (fun _ => logHeight₁_mul_le _ _)

theorem growth_add (hm : StrictMono m) (hx : Growth m x) (hy : Growth m y) :
    Growth m (x+y) := by
  obtain ⟨G,hG⟩ := lift_exists K
  rw [← hG x,← hG y,← map_add]
  apply growth_of
  exact linear_mono (linear_add (linear_add (linear_of_small (sublinear_const hm
    (totalWeight K * Real.log 2))) (hx _ (hG _))) (hy _ (hG _))) (fun _ => logHeight₁_add_le _ _)

theorem fee_add (S : Finset (FinitePlace K)) (a b : K) :
    fee S (a+b) ≤ fee S a + fee S b := by
  let z : Bool → K := fun i => if i then a else b
  obtain ⟨T,hS,h,h'⟩ := IntegralCost.family S (a+b) z
  have ha : ∀ v ∉ T, Real.posLog (v.val a) = 0 := h' true
  have hb : ∀ v ∉ T, Real.posLog (v.val b) = 0 := h' false
  rw [IntegralCost.cost_on hS h,IntegralCost.cost_on hS ha,
    IntegralCost.cost_on hS hb,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have hle := Real.posLog_le_posLog (neg_one_lt_zero.le.trans (v.val.nonneg (a+b))) (v.add_le a b)
  rcases le_total (v a) (v b) with hab | hba
  · rw [max_eq_right hab] at hle
    exact hle.trans (le_add_of_nonneg_left Real.posLog_nonneg)
  · rw [max_eq_left hba] at hle
    exact hle.trans (le_add_of_nonneg_right Real.posLog_nonneg)

theorem low_add (hx : Low S m x) (hy : Low S m y) : Low S m (x+y) := by
  obtain ⟨G,hG⟩ := lift_exists K
  rw [← hG x,← hG y,← map_add]
  apply low_of
  exact sublinear_squeeze ((hx _ (hG _)).add (hy _ (hG _))) (Eventually.of_forall
    (fun n => ⟨(IntegralCost.fee_le S _).1,fee_add S (G x n) (G y n)⟩))

theorem low_constant (hm : StrictMono m) (a : K) :
    Low S m (emit K (fun _ => a)) := low_of _ (sublinear_const hm _)

theorem low_zero (hm : StrictMono m) : Low S m (0 : Sequences K) := low_constant hm 0

theorem low_mul' (hx : Low S m x) (hy : Low S m y) :
    Low S m (x*y) := by
  obtain ⟨G,hG⟩ := lift_exists K
  rw [← hG x,← hG y,← map_mul]
  apply low_of
  apply sublinear_squeeze ((hx _ (hG _)).add (hy _ (hG _)))
  apply Eventually.of_forall
  intro n
  rw [Pi.mul_apply]
  by_cases a : G x n = 0
  · rw [a,zero_mul]
    exact ⟨(IntegralCost.fee_le _ _).1,le_add_of_nonneg_right (IntegralCost.fee_le _ _).1⟩
  by_cases b : G y n = 0
  · rw [b,mul_zero]
    exact ⟨(IntegralCost.fee_le _ _).1,le_add_of_nonneg_left (IntegralCost.fee_le _ _).1⟩
  exact mul_fee S a b

theorem sum (hm : StrictMono m) (s : Finset I) (w : I → Sequences K)
    (h : ∀ i, Growth m (w i) ∧ Low S m (w i)) :
    Growth m (∑ i ∈ s, w i) ∧ Low S m (∑ i ∈ s, w i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨growth_of (fun _ => (0:K)) (linear_of_small (sublinear_const hm _)), low_zero hm⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ⟨growth_add hm (h i).1 ih.1, low_add (h i).2 ih.2⟩

variable {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {E : Type} [Field E]
  (f : LocalFrame a K) (P : Split (f.W c) p l)

theorem laurent (hs : Weighted.Admissible f S) (φ : E →+* Sequences K)
    (hm : StrictMono m) (hsmall : SmallMap m φ)
    (z : ℕ → Fin k → ℤ)
    (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c))))
    (F : RingOf E f.s l) :
    Growth m (observe f φ P z m F) ∧ Low S m (observe f φ P z m F) := by
  rw [observe,evaluate]
  apply sum hm
  intro i
  have hc : Growth m (φ (F.coeff i)) := fun _ hy =>
    linear_of_small (hsmall _ _ hy.symm)
  have ho : Low S m (φ (F.coeff i)) := by
    intro y hy
    exact sublinear_squeeze (hsmall _ _ hy.symm) (Eventually.of_forall
      (fun n => IntegralCost.fee_le S (y n)))
  have heq := emit_mon (fun n => atT f (m n)) (fun n => atZ f P z (m n)) i
  rw [show mon (tG f m) (zG f P z m) i = _ from heq]
  refine ⟨growth_mul hc (growth_of _ (original_growth f P z hm he i)),low_mul' ho ?_⟩
  apply low_of
  have hfee (n : ℕ) : fee S (mon (atT f (m n)) (atZ f P z (m n)) i) = 0 :=
    outside_zero f P z (m n) (fun _ : Unit => i) (fun w hw _ => hs w hw _)
  simp only [hfee]
  exact sublinear_const hm _

end RPH.ObservedCost
