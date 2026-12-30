module

public import RPH.BoxCost

@[expose] public section


/-! Bounds for the height and the outside cost of a root of a monic equation. -/
noncomputable section
open NumberField Filter Module Height RPH.Moving RPH.Parameters RPH.GenericGerms
open RPH.GenericIndependence RPH.GenericBounds RPH.Box
open scoped Classical Topology
namespace RPH.IntegralCost

variable {K I : Type} [Field K] [Fintype I] {x : K} {a : I → K} {d : ℕ} {j : I → ℕ}

theorem arch (w : AbsoluteValue K ℝ) (hj : ∀ i, j i ≤ d)
    (he : x ^ (d+1) = ∑ i, a i * x ^ j i) :
    Real.posLog (w x) ≤ Real.log (Fintype.card I) + ∑ i, Real.posLog (w (a i)) := by
  refine le_trans (b := Real.posLog (∑ i, w (a i))) ?_ (by simpa only [Finset.card_univ] using Real.posLog_sum Finset.univ (fun i => w (a i)))
  by_cases hx : w x ≤ 1
  · rw [(Real.posLog_eq_zero_iff (w x)).mpr (by rwa [abs_of_nonneg (w.nonneg _)])]
    exact Real.posLog_nonneg
  have hx' : 1 < w x := lt_of_not_ge hx
  apply Real.posLog_le_posLog (le_trans (by norm_num) (w.nonneg _))
  apply le_of_mul_le_mul_right _ (pow_pos (zero_lt_one.trans hx') d)
  calc
    w x * w x ^ d = w (x ^ (d+1)) := by rw [map_pow,pow_succ']
    _ = w (∑ i, a i * x ^ j i) := by rw [he]
    _ ≤ ∑ i, w (a i * x ^ j i) := AbsoluteValue.sum_le _ _ _
    _ ≤ _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      rw [map_mul,map_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx'.le (hj i)) (w.nonneg _)

theorem finite (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w) (hj : ∀ i, j i ≤ d)
    (he : x ^ (d+1) = ∑ i, a i * x ^ j i) :
    Real.posLog (w x) ≤ ∑ i, Real.posLog (w (a i)) := by
  by_cases hx : w x ≤ 1
  · rw [(Real.posLog_eq_zero_iff (w x)).mpr (by rwa [abs_of_nonneg (w.nonneg _)])]
    exact Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
  have hx' : 1 < w x := lt_of_not_ge hx
  have hn : Finset.univ.Nonempty (α := I) := by
    by_contra! h
    have h0 : x ^ (d+1) = 0 := by rw [he,h,Finset.sum_empty]
    have hz := eq_zero_of_pow_eq_zero h0
    simp [hz] at hx
  obtain ⟨i,hi,h⟩ := hw.finset_image_add_of_nonempty
    (g := fun i => a i * x ^ j i) hn
  rw [← he,map_pow,pow_succ',map_mul,map_pow] at h
  apply le_trans _ (Finset.single_le_sum (f := fun i => Real.posLog (w (a i)))
    (fun _ _ => Real.posLog_nonneg) hi)
  apply Real.posLog_le_posLog (le_trans (by norm_num) (w.nonneg _))
  exact le_of_mul_le_mul_right (h.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx'.le (hj i)) (w.nonneg _)))
    (pow_pos (zero_lt_one.trans hx') d)

variable [NumberField K]

theorem support (x : K) :
    ∃ T : Finset (FinitePlace K), ∀ v ∉ T, Real.posLog (v.val x) = 0 := by
  by_cases hx : x = 0
  · exact ⟨∅,fun v _ => by simp [hx]⟩
  obtain ⟨T,hT⟩ := units_off_finite (x := fun _ : Unit => x) (fun _ => hx)
  exact ⟨T,fun v hv => by rw [hT v hv (),Real.posLog_one]⟩

theorem global_on {T : Finset (FinitePlace K)} (ht : ∀ v ∉ T, Real.posLog (v.val x) = 0) :
    logHeight₁ x = (∑ v : InfinitePlace K, v.mult * Real.posLog (v.val x)) +
      ∑ v ∈ T, Real.posLog (v.val x) := by
  rw [NumberField.logHeight₁_eq]
  simp only [FinitePlace.coe_apply,InfinitePlace.coe_apply]
  congr 1
  exact finsum_eq_sum_of_support_subset _ (fun v hv => by_contradiction fun h => hv (ht v h))

theorem cost_on {S T : Finset (FinitePlace K)} (hs : S ⊆ T)
    (ht : ∀ v ∉ T, Real.posLog (v.val x) = 0) :
    fee S x = ∑ v ∈ T \ S, Real.posLog (v.val x) := by
  have hn (v : FinitePlace K) : supNorm v.val (fun _ : Unit => x) = v.val x := by
    obtain ⟨i,hi⟩ := norm_attained v.val (fun _ : Unit => x)
    exact hi.symm
  unfold fee outsidePlus
  simp only [hn,← Real.posLog_apply]
  rw [finsum_eq_sum_of_support_subset _ (s := T),← Finset.sum_sdiff hs]
  · exact add_sub_cancel_right ..
  · exact fun v hv => by_contradiction fun h => hv (ht v h)

theorem family (S : Finset (FinitePlace K)) (x : K) (a : I → K) :
    ∃ T : Finset (FinitePlace K), S ⊆ T ∧
      (∀ v ∉ T, Real.posLog (v.val x) = 0) ∧
      ∀ i, ∀ v ∉ T, Real.posLog (v.val (a i)) = 0 := by
  obtain ⟨U,hU⟩ := support x
  choose V hV using fun i => support (a i)
  refine ⟨(S ∪ U) ∪ Finset.univ.biUnion V,Finset.subset_union_left.trans Finset.subset_union_left,
    fun v hv => hU v (fun h => hv (Finset.mem_union_left _ (Finset.mem_union_right _ h))),?_⟩
  exact fun i v hv => hV i v (fun h => hv (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,h⟩)))

theorem fee_le (S : Finset (FinitePlace K)) (x : K) :
    0 ≤ fee S x ∧ fee S x ≤ logHeight₁ x := by
  obtain ⟨T,hs,hT,_⟩ := family S x (fun _ : Unit => x)
  rw [cost_on hs hT,global_on hT]
  refine ⟨Finset.sum_nonneg (fun _ _ => Real.posLog_nonneg),?_⟩
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg (fun _ _ =>
    mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)) ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Real.posLog_nonneg)

theorem fee_root (S : Finset (FinitePlace K)) (hj : ∀ i, j i ≤ d)
    (he : x ^ (d+1) = ∑ i, a i * x ^ j i) :
    fee S x ≤ ∑ i, fee S (a i) := by
  obtain ⟨T,hs,hT,ha⟩ := family S x a
  rw [cost_on hs hT]
  simp_rw [fun i => cost_on hs (ha i)]
  rw [Finset.sum_comm (s := Finset.univ)]
  exact Finset.sum_le_sum fun v _ => finite v.val (fun x y => v.add_le x y) hj he

theorem height_root (hj : ∀ i, j i ≤ d)
    (he : x ^ (d+1) = ∑ i, a i * x ^ j i) :
    logHeight₁ x ≤ (∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (Fintype.card I)) +
      ∑ i, logHeight₁ (a i) := by
  obtain ⟨T,_,hT,ha⟩ := family ∅ x a
  rw [global_on hT]
  simp_rw [fun i => global_on (ha i)]
  rw [Finset.sum_add_distrib,← add_assoc,Finset.sum_comm (s := Finset.univ)
      (t := (Finset.univ : Finset (InfinitePlace K))),Finset.sum_comm (s := Finset.univ) (t := T),
    ← Finset.sum_add_distrib]
  refine add_le_add (Finset.sum_le_sum (fun v _ => ?_)) (Finset.sum_le_sum fun v _ =>
    finite v.val (fun x y => v.add_le x y) hj he)
  rw [← Finset.mul_sum,← mul_add]
  exact mul_le_mul_of_nonneg_left (arch v.val hj he) (Nat.cast_nonneg _)

end RPH.IntegralCost
