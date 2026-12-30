module

public import RPH.GenericWeights

@[expose] public section


/-! The affine-degree-zero case of genericity by exchange, with arbitrary
small moving coefficients in the fixed number field. -/
noncomputable section
open NumberField Height Filter Module RPH.Moving RPH.GenericWeights
open scoped Classical Topology
namespace RPH.GenericTorus
variable {k : ℕ} {K J : Type} [Field K] [NumberField K] [Fintype J] {a : ℕ → Fin k → ℝ}
    (f : LocalFrame a K) {S : Finset (FinitePlace K)} {m : ℕ → ℕ}

def evaluate (x : J → K) : Dual K (J → K) :=
  ∑ i, x i • LinearMap.proj i

omit [NumberField K] in
theorem eval_basis (x : J → K) (i : J) :
    evaluate x (Pi.basisFun K J i) = x i := by
  rw [evaluate,LinearMap.sum_apply,Finset.sum_eq_single i]
  · simp [Pi.basisFun_apply]
  · intro j _ hj
    simp [Pi.basisFun_apply,hj]
  · simp

omit [NumberField K] in
theorem eval_ones (x : J → K) :
    evaluate x (fun _ => 1) = ∑ j, x j := by simp [evaluate,LinearMap.sum_apply]

theorem powers_bounds [Nonempty J] (hm : Tendsto m atTop atTop)
    (g : J → K) (hg : ∀ i, g i ≠ 0) (hs : ∀ v ∉ S, ∀ i, v.val (g i) = 1)
    (y : ℕ → J → K) (hy : ∀ i, ∀ᶠ n in atTop, y n i ≠ 0)
    (hh : ∀ i, Sublinear m (fun n => logHeight₁ (y n i))) :
    let X := fun n i => y n i * (g i)^(m n)
    Sublinear m (fun n => outsidePlus S (X n)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ i, logHeight₁ (X n i) / (m n:ℝ) ≤ C := by
  intro X
  let x := fun n i => (g i)^m n
  have hx (n) : outsidePlus S (x n) = 0 := by
    rw [outside_on (T := S) (Finset.Subset.refl S)]
    · simp
    · intro v hv i
      simp [x,hs v hv i]
  constructor
  · have ht : Sublinear m (fun n => ∑ j, logHeight₁ (y n j)) := by
      unfold Sublinear at *
      simpa [Finset.sum_div] using tendsto_finsetSum Finset.univ (fun j _ => hh j)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    · filter_upwards [eventually_all.mpr hy] with n hn
      apply div_nonneg _ (Nat.cast_nonneg _)
      have hz (i : J) : X n i ≠ 0 := mul_ne_zero (hn i) (pow_ne_zero _ (hg i))
      obtain ⟨T,hT⟩ := units_off_finite hz
      rw [outside_on (T := S ∪ T) Finset.subset_union_left (fun v hv i =>
        hT v (fun h => hv (Finset.mem_union_right _ h)) i)]
      exact Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
    · filter_upwards [eventually_all.mpr hy] with n hn
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact (outside_scaled S (x := x n) (a := y n) (fun i => pow_ne_zero _ (hg i)) hn id).2.trans
        (by rw [hx,zero_add])
  · obtain ⟨B,hB⟩ := Finite.exists_le (fun i => logHeight₁ (g i))
    refine ⟨1+max 0 B,by positivity,?_⟩
    filter_upwards [hm.eventually (eventually_gt_atTop 0),eventually_all.mpr
      (fun i => (hh i).eventually (gt_mem_nhds zero_lt_one))] with n hn he i
    apply (div_le_div_of_nonneg_right (logHeight₁_mul_le _ _) (Nat.cast_nonneg (m n))).trans
    rw [add_div,logHeight₁_pow,mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne' : (m n:ℝ) ≠ 0)]
    exact add_le_add (he i).le ((hB i).trans (le_max_right _ _))


theorem exchange_powers [Nonempty J] (st : FixedST K) (hm : Tendsto m atTop atTop)
    (u : J → Fin f.s → ℤ) (u₀ : Fin f.s → ℤ)
    (y : ℕ → J → K) (y₀ : ℕ → K)
    (hy : ∀ i, ∀ᶠ n in atTop, y n i ≠ 0) (hy₀ : ∀ᶠ n in atTop, y₀ n ≠ 0)
    (hh : ∀ i, Sublinear m (fun n => logHeight₁ (y n i)))
    (hh₀ : Sublinear m (fun n => logHeight₁ (y₀ n)))
    (hn : ∀ w : J → K, w ≠ 0 → ∀ᶠ n in atTop,
      ∑ i, y n i * f.value (u i) ^ m n * w i ≠ 0)
    (hr : ∀ᶠ n in atTop, ∑ i, y n i * f.value (u i) ^ m n =
      y₀ n * f.value u₀ ^ m n) :
    ∀ i, u i = u₀ := by
  let g := fun i => f.value (u i)
  let g₀ := f.value u₀
  let X := fun n i => y n i * g i ^ m n
  let b := Pi.basisFun K J
  let r := fun _ : J => (1:K)
  let ev := fun n => evaluate (X n)
  obtain ⟨T,hT⟩ := units_off_finite (x := fun j : Option J => j.elim g₀ g)
    (by rintro (_|i); exact value_ne f _; exact value_ne f _)
  have hT' (v) (hv : v ∉ T) (i) : v.val (g i) = 1 := hT v hv (some i)
  have h0 (v) (hv : v ∉ T) : v.val g₀ = 1 := hT v hv none
  obtain ⟨hout,C,hC,hB⟩ := powers_bounds hm g (fun i => value_ne f _) hT' y hy hh
  have hev (w : J → K) (hw : w ≠ 0) : ∀ᶠ n in atTop, ev n w ≠ 0 := by
    simpa only [ev,evaluate,X,g,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
      LinearMap.proj_apply] using hn w hw
  have he (n i) : ev n (b i) = X n i := eval_basis _ _
  have hlow : MovingLower K (observed (S := T) ev m) J := by
    apply moving_bases st T hm b ev (fun a _ => a) hev _ _ _ hC
    · simpa only [he] using hB
    · exact fun a w => Eventually.of_forall fun n => map_smul (ev n) a w
    · exact fun a => (tendsto_const_nhds (x := logHeight₁ a)).div_atTop
        (tendsto_natCast_atTop_atTop.comp hm)
    · simpa only [he] using hout
  let wt := fun (v : Moving.Place T) i => localLog v (g i)
  let wt₀ := fun (v : Moving.Place T) => localLog v g₀
  have hb (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ (v : Moving.Place T) i,
      observed ev m v (b i) n ≤ wt v i + ε ∧ observed ev m v r n ≤ wt₀ v + ε := by
    apply eventually_all.mpr
    intro v
    apply eventually_all.mpr
    intro i
    have h₁ := local_limit v hm (hy i) (hh i) (value_ne f (u i))
    have h₂ := local_limit v hm hy₀ hh₀ (value_ne f u₀)
    filter_upwards [hr,h₁.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)),
      h₂.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))] with n h h₁ h₂
    have h' : ev n r = y₀ n * g₀ ^ m n := (eval_ones (X n)).trans h
    rw [observed,he,observed,h']
    exact ⟨h₁.le,h₂.le⟩
  intro i
  apply character_eq f (fun v hv => hT' v hv i) h0
  intro v
  apply exchange_weight (fun _ => b) (fun _ => r) _ wt wt₀ hlow hb
    (fun j => product_formula (value_ne f _) (fun w hw => hT' w hw j)) v i
  simp [b,r]

theorem sum_nonzero (st : FixedST K) (hm : Tendsto m atTop atTop)
    (T : Finset (Fin f.s → ℤ)) (hT : T.Nonempty)
    (b : (Fin f.s → ℤ) → ℕ → K)
    (hb : ∀ i ∈ T, ∀ᶠ n in atTop, b i n ≠ 0)
    (hh : ∀ i ∈ T, Sublinear m (fun n => logHeight₁ (b i n))) :
    ∀ᶠ n in atTop, ∑ i ∈ T, b i n * f.value i ^ m n ≠ 0 := by
  induction T using Finset.strongInductionOn generalizing b with
  | _ T ih =>
    obtain ⟨t,ht⟩ := hT
    let A := T.erase t
    have ha : A ⊂ T := Finset.erase_ssubset ht
    by_cases hA : A.Nonempty
    case neg =>
      have he : T = {t} := by
        rw [← Finset.insert_erase ht,show T.erase t = ∅ from Finset.not_nonempty_iff_eq_empty.mp hA]
        rfl
      filter_upwards [hb t ht] with n hn
      rw [he,Finset.sum_singleton]
      exact mul_ne_zero hn (pow_ne_zero _ (value_ne f _))
    let : Nonempty ↥A := Finset.nonempty_coe_sort.mpr hA
    have hsub (i : ↥A) : i.val ∈ T := ha.1 i.property
    have hi (w : ↥A → K) (hw : w ≠ 0) :
        ∀ᶠ n in atTop, ∑ i : ↥A, b i n * f.value i ^ m n * w i ≠ 0 := by
      let W (i : Fin f.s → ℤ) := if h : i ∈ A then w ⟨i,h⟩ else 0
      have hW (i : ↥A) : W i = w i := dite_eq_left i.property
      let D := A.filter (fun i => W i ≠ 0)
      have hD : D.Nonempty := by
        by_contra h
        apply hw
        funext i
        by_contra hn
        have : i.val ∈ D := Finset.mem_filter.mpr ⟨i.property,by rw [hW];exact hn⟩
        exact h ⟨_,this⟩
      have hdt : D ⊂ T := (Finset.filter_subset _ _).trans_ssubset ha
      have hc (i) (hi : i ∈ D) : W i ≠ 0 := (Finset.mem_filter.mp hi).2
      have hstep := ih D hdt hD (fun i n => b i n * W i)
        (fun i hi => (hb i (hdt.1 hi)).mono fun n hn => mul_ne_zero hn (hc i hi))
        (fun i hi => ((hh i (hdt.1 hi)).add (show Sublinear m (fun _ => logHeight₁ (W i)) from
          (tendsto_const_nhds (x := logHeight₁ (W i))).div_atTop
            (tendsto_natCast_atTop_atTop.comp hm))).mono (fun n => by positivity)
          (fun n => logHeight₁_mul_le _ _))
      filter_upwards [hstep] with n hn
      have he : ∑ i ∈ D, b i n * W i * f.value i ^ m n =
          ∑ i : ↥A, b i n * f.value i ^ m n * w i := by
        calc
          _ = ∑ i ∈ A, b i n * W i * f.value i ^ m n := by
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
    by_contra hbad
    have hf : ∃ᶠ n in atTop, ∑ i ∈ T, b i n * f.value i ^ m n = 0 := hbad
    obtain ⟨r,hr,he⟩ := extraction_of_frequently_atTop hf
    have hrel (n) : ∑ i : ↥A, b i (r n) * f.value i ^ m (r n) =
        -b t (r n) * f.value t ^ m (r n) := by
      have h := he n
      rw [← Finset.add_sum_erase _ _ ht] at h
      rw [neg_mul,eq_neg_iff_add_eq_zero,add_comm]
      rw [← Finset.sum_attach] at h
      exact h
    have heq := exchange_powers f st (hm.comp hr.tendsto_atTop)
      (fun i : ↥A => i.val) t (fun n i => b i (r n)) (fun n => -b t (r n))
      (fun i => hr.tendsto_atTop.eventually (hb i (hsub i)))
      (hr.tendsto_atTop.eventually ((hb _ ht).mono fun _ hn => neg_ne_zero.mpr hn))
      (fun i => (hh i (hsub i)).restrict hr)
      (by simpa only [logHeight₁_neg,Function.comp_def] using (hh t ht).restrict hr)
      (fun w hw => hr.tendsto_atTop.eventually (hi w hw)) (Eventually.of_forall hrel)
    obtain ⟨i,hi⟩ := hA
    exact (Finset.mem_erase.mp hi).1 (heq ⟨i,hi⟩)

end RPH.GenericTorus
