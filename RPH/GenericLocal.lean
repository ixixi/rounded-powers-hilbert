module

public import RPH.GenericTorus
public import RPH.Parameters

@[expose] public section


/-! A one-place upper bound forces all growing coefficients to vanish. -/
noncomputable section
open NumberField Height Filter Module RPH.Moving RPH.GenericWeights RPH.GenericTorus
open scoped Classical Topology
namespace RPH.GenericLocal
variable {k : ℕ} {K : Type} [Field K] [NumberField K] {a : ℕ → Fin k → ℝ}
    (f : LocalFrame a K) {m : ℕ → ℕ}

theorem parameter_sum (st : FixedST K) (hm : StrictMono m)
    {ι : Type} (x : ℕ → ι → K)
    (hx : ∀ i, Sublinear m (fun n => logHeight₁ (x n i))) (h : Parameters.Generic x) :
    let _ := Parameters.prime x h
    ∃ φ : FractionRing (MvPolynomial ι K ⧸ Parameters.equations x) →+* Parameters.Sequences K,
    (∀ P : MvPolynomial ι K, φ (algebraMap _ _ (Ideal.Quotient.mk (Parameters.equations x) P)) =
      Parameters.ev x P) ∧
    ∀ F : (Fin f.s → ℤ) →₀ FractionRing (MvPolynomial ι K ⧸ Parameters.equations x), F ≠ 0 →
      ∀ y : (Fin f.s → ℤ) → ℕ → K, (∀ i ∈ F.support, φ (F i) = ↑(y i)) →
        ∀ᶠ n in atTop, ∑ i ∈ F.support, y i n * f.value i ^ m n ≠ 0 := by
  intro hp
  obtain ⟨φ,hφ,hs⟩ := Parameters.small_field x hm hx h
  refine ⟨φ,hφ,fun F hF y hy => ?_⟩
  have hstep (i) (hi : i ∈ F.support) : (∀ᶠ n in atTop, y i n ≠ 0) ∧
      Sublinear m (fun n => logHeight₁ (y i n)) := by
    obtain ⟨z,hz,hn,hh⟩ := hs _ (Finsupp.mem_support_iff.mp hi)
    have he := Germ.coe_eq.mp ((hy i hi).symm.trans hz)
    constructor
    · filter_upwards [he,hn] with n h hn
      rwa [h]
    · apply Tendsto.congr' _ hh
      filter_upwards [he] with n h
      rw [h]
  exact sum_nonzero f st hm.tendsto_atTop _ (Finsupp.support_nonempty_iff.mpr hF) y
    (fun i hi => (hstep i hi).1) (fun i hi => (hstep i hi).2)

theorem all_rows (st : FixedST K) (hm : Tendsto m atTop atTop)
    (T : Finset (Fin f.s → ℤ)) (b : (Fin f.s → ℤ) → ℕ → K)
    (hb : ∀ i ∈ T, ∀ᶠ n in atTop, b i n ≠ 0)
    (hh : ∀ i ∈ T, Sublinear m (fun n => logHeight₁ (b i n)))
    (w : ↥T → K) (hw : w ≠ 0) :
    ∀ᶠ n in atTop, ∑ i : ↥T, b i n * f.value i ^ m n * w i ≠ 0 := by
  let W (i : Fin f.s → ℤ) := if h : i ∈ T then w ⟨i,h⟩ else 0
  have hW (i : ↥T) : W i = w i := dite_eq_left i.property
  let D := T.filter (fun i => W i ≠ 0)
  have hD : D.Nonempty := by
    by_contra h
    apply hw
    funext i
    by_contra hn
    exact h ⟨i,Finset.mem_filter.mpr ⟨i.property,by rw [hW];exact hn⟩⟩
  have hc (i) (hi : i ∈ D) : W i ≠ 0 := (Finset.mem_filter.mp hi).2
  have ht : D ⊆ T := Finset.filter_subset _ _
  have hstep := sum_nonzero f st hm D hD (fun i n => b i n * W i)
    (fun i hi => (hb i (ht hi)).mono fun n hn => mul_ne_zero hn (hc i hi))
    (fun i hi => ((hh i (ht hi)).add (show Sublinear m (fun _ => logHeight₁ (W i)) from
      (tendsto_const_nhds (x := logHeight₁ (W i))).div_atTop
        (tendsto_natCast_atTop_atTop.comp hm))).mono (fun n => by positivity)
      (fun n => logHeight₁_mul_le _ _))
  filter_upwards [hstep] with n hn
  have he : ∑ i ∈ D, b i n * W i * f.value i ^ m n =
      ∑ i : ↥T, b i n * f.value i ^ m n * w i := by
    calc
      _ = ∑ i ∈ T, b i n * W i * f.value i ^ m n := by
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro i hi h
          have : W i = 0 := by
            by_contra hn
            exact h (Finset.mem_filter.mpr ⟨hi,hn⟩)
          simp [this]
      _ = _ := by
        rw [← Finset.sum_attach]
        exact Finset.sum_congr rfl fun i _ => by rw [hW]; ring
  exact he ▸ hn

/-- Positive local logarithms, unnormalised. -/
def LocallySmall (v : AbsoluteValue K ℝ) (m : ℕ → ℕ) (x : ℕ → K) : Prop :=
  Sublinear m (fun n => Real.posLog (v (x n)))

theorem local_bound (st : FixedST K) (hm : Tendsto m atTop atTop)
    (T : Finset (Fin f.s → ℤ)) (b : (Fin f.s → ℤ) → ℕ → K)
    (hb : ∀ i ∈ T, ∀ᶠ n in atTop, b i n ≠ 0)
    (hh : ∀ i ∈ T, Sublinear m (fun n => logHeight₁ (b i n)))
    {S : Finset (FinitePlace K)} (hs : ∀ v ∉ S, ∀ i ∈ T, v.val (f.value i) = 1)
    (v : Moving.Place S)
    (h : LocallySmall (absolute v) m (fun n => ∑ i ∈ T, b i n * f.value i ^ m n))
    (i : ↥T) : absolute v (f.value i) ≤ 1 := by
  let : Nonempty ↥T := ⟨i⟩
  let g := fun j : ↥T => f.value j
  let X := fun n (j : ↥T) => b j n * g j ^ m n
  let B := Pi.basisFun K ↥T
  let ev := fun n => evaluate (X n)
  obtain ⟨hout,C,hC,hB⟩ := powers_bounds hm g (fun _ => value_ne f _)
    (fun w hw j => hs w hw _ j.property) (fun n j => b j n)
    (fun j => hb j j.property) (fun j => hh j j.property)
  have hev (w : ↥T → K) (hw : w ≠ 0) : ∀ᶠ n in atTop, ev n w ≠ 0 := by
    simpa only [ev,evaluate,X,g,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
      LinearMap.proj_apply] using all_rows f st hm T b hb hh w hw
  have he (n j) : ev n (B j) = X n j := eval_basis _ _
  have hlow : MovingLower K (observed (S := S) ev m) ↥T := by
    apply moving_bases st S hm B ev (fun a _ => a) hev _ _ _ hC
    · simpa only [he] using hB
    · exact fun a w => Eventually.of_forall fun n => map_smul (ev n) a w
    · exact fun a => (tendsto_const_nhds (x := logHeight₁ a)).div_atTop
        (tendsto_natCast_atTop_atTop.comp hm)
    · simpa only [he] using hout
  let wt := fun (w : Moving.Place S) j => localLog w (g j)
  let r (w : Moving.Place S) := if w = v then (fun _ : ↥T => (1:K)) else B i
  let wr (w : Moving.Place S) := if w = v then 0 else wt w i
  have hd : (0:ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hw : 0 < weight v := by
    cases v with
    | inl w => change 0 < (w.mult:ℝ); exact_mod_cast InfinitePlace.mult_pos (w := w)
    | inr => exact zero_lt_one
  have hv (w : Moving.Place S) (j : ↥T) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, observed ev m w (B j) n ≤ wt w j + ε := by
    have h₁ := local_limit w hm (hb j j.property) (hh j j.property) (value_ne f j)
    filter_upwards [h₁.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))] with n hn
    rw [observed,he]
    exact hn.le
  have hr (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ (w : Moving.Place S) j,
      observed ev m w (B j) n ≤ wt w j + ε ∧ observed ev m w (r w) n ≤ wr w + ε := by
    refine eventually_all.mpr fun w => eventually_all.mpr fun j => (hv w j ε hε).and ?_
    by_cases hwv : w = v
    · subst w
      have hs' := Sublinear.const_mul h (weight v / (Module.finrank ℚ K:ℝ))
      filter_upwards [hs'.eventually (gt_mem_nhds hε)] with n hn
      have e : ev n (r v) = ∑ i ∈ T, b i n * f.value i ^ m n := by
        simp only [r,ite_true,ev,eval_ones]
        conv_rhs => rw [← Finset.sum_attach]
        rfl
      simp only [observed,e,wr,ite_true,zero_add]
      refine le_trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) hn.le
      rw [localLog,mul_div_right_comm]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg hw.le hd.le)
    · simpa only [r,wr,ite_eq_right hwv] using hv w i ε hε
  have hle := exchange_weight (fun _ => B) r _ wt wr hlow hr
    (fun j => product_formula (value_ne f _) (fun w hw => hs w hw _ j.property)) v i
    (by simp [B,r])
  simp only [wr,ite_true,wt,localLog] at hle
  by_contra! hn
  exact (not_lt_of_ge hle) (div_pos (mul_pos hw (Real.log_pos hn)) hd)

theorem growing_zero (st : FixedST K) (hm : Tendsto m atTop atTop)
    (T : Finset (Fin f.s → ℤ)) (b : (Fin f.s → ℤ) → ℕ → K)
    (hh : ∀ i ∈ T, Sublinear m (fun n => logHeight₁ (b i n)))
    {S : Finset (FinitePlace K)} (v : Moving.Place S)
    (h : LocallySmall (absolute v) m (fun n => ∑ i ∈ T, b i n * f.value i ^ m n))
    (i) (hi : i ∈ T) (hg : 1 < absolute v (f.value i)) :
    ∀ᶠ n in atTop, b i n = 0 := by
  by_contra hf
  have h' : ∃ᶠ n in atTop, ∃ D ∈ T.powerset, i ∈ D ∧ D = T.filter (fun j => b j n ≠ 0) := by
    apply (not_eventually.mp hf).mono
    intro n hn
    exact ⟨_,Finset.mem_powerset.mpr (Finset.filter_subset _ _),Finset.mem_filter.mpr ⟨hi,hn⟩,rfl⟩
  obtain ⟨D,hD,hf⟩ := T.powerset.frequently_exists.mp h'
  have hdt := Finset.mem_powerset.mp hD
  obtain ⟨r,hr,he⟩ := extraction_of_frequently_atTop hf
  obtain ⟨T',ht⟩ := units_off_finite (x := fun j : ↥D => f.value j) (fun _ => value_ne f _)
  have hv : ∃ w : Moving.Place (S ∪ T'), absolute w = absolute v := by
    cases v with
    | inl v => exact ⟨.inl v,rfl⟩
    | inr v => exact ⟨.inr ⟨v,Finset.mem_union_left _ v.property⟩,rfl⟩
  obtain ⟨w,hw⟩ := hv
  apply (not_le_of_gt hg)
  rw [← hw]
  apply local_bound f st (hm.comp hr.tendsto_atTop) D (fun j n => b j (r n)) _ _ _ w _ ⟨i,(he 0).1⟩
  · intro j hj
    refine Eventually.of_forall fun n => ?_
    rw [(he n).2] at hj
    exact (Finset.mem_filter.mp hj).2
  · exact fun j hj => (hh j (hdt hj)).restrict hr
  · exact fun v hv j hj => ht v (fun h => hv (Finset.mem_union_right _ h)) ⟨j,hj⟩
  · rw [hw]
    apply Tendsto.congr' _ (Sublinear.restrict h hr)
    refine Eventually.of_forall fun n => ?_
    have hx : ∑ j ∈ D, b j (r n) * f.value j ^ m (r n) =
        ∑ j ∈ T, b j (r n) * f.value j ^ m (r n) := by
      apply Finset.sum_subset hdt
      intro j hj h
      have : b j (r n) = 0 := by
        by_contra hn
        exact h (by rw [(he n).2]; exact Finset.mem_filter.mpr ⟨hj,hn⟩)
      rw [this,zero_mul]
    simp only [Function.comp_apply,hx]

end RPH.GenericLocal
