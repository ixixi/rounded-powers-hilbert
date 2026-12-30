module

public import RPH.LocalGrowth
public import RPH.GenericImage

@[expose] public section


/-! Arithmetic bounds for the actual rows and their local translates. -/
noncomputable section
open NumberField Height Filter Module RPH.Projection RPH.Moving RPH.GenericWeights
open RPH.GenericLinear RPH.GenericLocal RPH.GenericBox RPH.GenericTranslation
open scoped Classical Topology
namespace RPH.GenericBounds
variable {k l p c : ℕ} {K A : Type} [Field K] [NumberField K] {a : ℕ → Fin k → ℝ}
    (f : LocalFrame a K) {m : ℕ → ℕ} {S : Finset (FinitePlace K)}

def atZ (P : Split (f.W c) p l) (z : ℕ → Fin k → ℤ) (n : ℕ) (j : Fin l) : K :=
  z (f.M*n+c) (P.pick j)

def atT (n : ℕ) (u : Fin f.s → ℤ) := f.value u ^ n

def atU (P : Split (f.W c) p l) (z : ℕ → Fin k → ℤ) (n : ℕ) (v : RPH.Place K)
    (j : Fin l) : K :=
  atZ f P z n j -
    (∑ u ∈ f.support, f.value u ^ n • f.coeff c v (f.value u)) (P.pick j)

def linearGrowth (m : ℕ → ℕ) (h : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, h n / (m n : ℝ) ≤ C

theorem linear_of_small {x : ℕ → ℝ} (h : Sublinear m x) : linearGrowth m x :=
  ⟨1,zero_lt_one,(h.eventually (gt_mem_nhds zero_lt_one)).mono (fun _ h => h.le)⟩

theorem linear_add {x y : ℕ → ℝ} (hx : linearGrowth m x) (hy : linearGrowth m y) :
    linearGrowth m (fun n => x n + y n) := by
  obtain ⟨C,hC,hx⟩ := hx
  obtain ⟨D,hD,hy⟩ := hy
  refine ⟨C+D,add_pos hC hD,?_⟩
  filter_upwards [hx,hy] with n h₁ h₂
  rw [add_div]
  exact add_le_add h₁ h₂

theorem linear_scale {x : ℕ → ℝ} (hx : linearGrowth m x) {a : ℝ} (ha : 0 ≤ a) :
    linearGrowth m (fun n => a * x n) := by
  obtain ⟨C,hC,hx⟩ := hx
  refine ⟨1+a*C,by positivity,?_⟩
  filter_upwards [hx] with n h
  rw [mul_div_assoc]
  linarith [mul_le_mul_of_nonneg_left h ha]

theorem linear_mono {x y : ℕ → ℝ} (hx : linearGrowth m x) (h : ∀ n, y n ≤ x n) :
    linearGrowth m y := by
  obtain ⟨C,hC,hx⟩ := hx
  exact ⟨C,hC,hx.mono fun n hn => (div_le_div_of_nonneg_right (h n) (Nat.cast_nonneg _)).trans hn⟩

theorem linear_time (hm : StrictMono m) : linearGrowth m (fun n => (m n : ℝ)) := by
  refine ⟨1,zero_lt_one,?_⟩
  filter_upwards [hm.tendsto_atTop.eventually (eventually_gt_atTop 0)] with n hn
  exact (div_self (by exact_mod_cast hn.ne' : (m n:ℝ) ≠ 0)).le

theorem raw_bound (a : Fin k → ℝ) (n : ℕ) (z : Fin k → ℤ) (j : Fin k) :
    logHeight₁ (z j : ℚ) ≤ Real.log 2 + logError a n z + n * Real.posLog (a j) := by
  have h : |(z j : ℝ) - a j ^ n| ≤ errorSize a n z := Finset.le_sup'
    (fun t : Option (Fin k) => t.elim 1 (fun i => |(z i : ℝ) - a i ^ n|))
    (Finset.mem_univ (some j))
  have he := Real.posLog_le_posLog (neg_one_lt_zero.le.trans (abs_nonneg _)) h
  rw [Real.posLog_eq_log ((one_le_errorSize a n z).trans (le_abs_self _))] at he
  rw [Small.int_height,max_comm,← Real.posLog_eq_log_max_one (abs_nonneg _)]
  have he' := Real.posLog_add (x := (z j : ℝ) - a j ^ n) (y := a j ^ n)
  rw [sub_add_cancel,Real.posLog_pow] at he'
  simp only [Real.posLog_abs] at he ⊢
  exact he'.trans (add_le_add (add_le_add le_rfl he) le_rfl)

theorem integer_growth (P : Split (f.W c) p l) (z : ℕ → Fin k → ℤ)
    (hm : StrictMono m)
    (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c)))) (j : Fin l) :
    linearGrowth m (fun n => logHeight₁ (atZ f P z (m n) j)) := by
  obtain ⟨A,B,_,hB,hgrow⟩ := f.center_growth c (P.pick j)
  have ht : linearGrowth m (fun n => Real.posLog (a (f.M*m n+c) (P.pick j))) :=
    linear_mono (linear_add (linear_of_small (sublinear_const hm A))
      (linear_scale (linear_time hm) hB)) (fun n => hgrow (m n))
  have h := linear_add (linear_add (linear_of_small (sublinear_const hm (Real.log 2)))
    (linear_of_small (Small.rescale f.pos hm.tendsto_atTop (fun _ => logErrorAt_nonneg _ _ _) he))) ht
  simp only [atZ,Small.int_cast_height K]
  apply linear_scale _ (Nat.cast_nonneg _)
  apply linear_mono h
  intro n
  rw [Small.int_height,max_comm,← Real.posLog_eq_log_max_one (abs_nonneg _),Real.posLog_abs]
  exact f.integer_bound c (m n) _ _

theorem original_growth (P : Split (f.W c) p l) (z : ℕ → Fin k → ℤ)
    (hm : StrictMono m)
    (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c)))) (i : Index f.s l) :
    linearGrowth m (fun n => logHeight₁ (mon (atT f (m n)) (atZ f P z (m n)) i)) := by
  have ht : linearGrowth m (fun n => logHeight₁ (atT f (m n) i.1)) := by
    simp only [atT,logHeight₁_pow,mul_comm (m _ : ℝ)]
    exact linear_scale (linear_time hm) (by positivity)
  have hz (s : Finset (Fin l)) : linearGrowth m (fun n =>
      ∑ j ∈ s, logHeight₁ (atZ f P z (m n) j ^ i.2 j)) := by
    induction s using Finset.induction_on with
    | empty => simpa using (linear_of_small (sublinear_const hm 0))
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj,logHeight₁_pow] at ih ⊢
      exact linear_add (linear_scale (integer_growth f P z hm he j) (Nat.cast_nonneg _)) ih
  apply linear_mono (linear_add ht (hz Finset.univ))
  intro n
  exact (logHeight₁_mul_le _ _).trans (add_le_add le_rfl (logHeight₁_prod_le _ _))

theorem outside_zero (P : Split (f.W c) p l) (z : ℕ → Fin k → ℤ) (n : ℕ)
    [Fintype A] [Nonempty A] (i : A → Index f.s l)
    (hs : ∀ w ∉ S, ∀ j, w.val (f.value (i j).1) = 1) :
    outsidePlus S (fun j => mon (atT f n) (atZ f P z n) (i j)) = 0 := by
  unfold outsidePlus
  rw [finsum_eq_sum_of_support_subset _ (s := S),sub_self]
  intro w hw
  by_contra hn
  obtain ⟨j,hj⟩ := norm_attained w.val (fun j => mon (atT f n) (atZ f P z n) (i j))
  apply hw
  change Real.posLog (supNorm w.val _) = 0
  rw [← hj,Real.posLog_eq_zero_iff,abs_of_nonneg (w.val.nonneg _)]
  rw [mon,atT,map_mul,map_pow,hs w hn,one_pow,one_mul,powProduct,map_prod]
  have hu : IsNonarchimedean w.val := fun x y => w.add_le x y
  apply Finset.prod_le_one₀ (fun _ _ => w.val.nonneg _)
  intro t _
  rw [map_pow]
  exact pow_le_one₀ (w.val.nonneg _) (hu.apply_intCast_le_one
    (map_zero_le w.val 1) (map_one w.val) (map_neg_eq_map w.val))

theorem translated_nonzero (st : FixedST K) (P : Split (f.W c) p l)
    (hm : StrictMono m) (z : ℕ → Fin k → ℤ)
    (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c)))) (v : RPH.Place K) (j : Fin l) :
    ∀ᶠ n in atTop, atU f P z (m n) v j ≠ 0 := by
  have h := linear_nonzero f st P hm z he f.support
    (fun u _ => -f.coeff c v (f.value u) (P.pick j))
    (fun _ _ => sublinear_const hm _) (fun _ => Pi.single j 1)
    (fun _ => sublinear_const hm _)
    (Eventually.of_forall fun _ h => (one_ne_zero (α := K)) (by simpa using congrFun h j))
  filter_upwards [h] with n hn
  have e : (∑ i : Fin l, (Pi.single j 1 : Fin l → K) i *
      (z (f.M*m n+c) (P.pick i) : K)) = (z (f.M*m n+c) (P.pick j) : K) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  rw [e] at hn
  simp only [neg_mul,Finset.sum_neg_distrib,neg_add_eq_sub] at hn
  simp only [atU,atZ,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simpa only [mul_comm (f.coeff _ _ _ _)] using hn

theorem translated_small (P : Split (f.W c) p l)
    (hm : StrictMono m) (z : ℕ → Fin k → ℤ)
    (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c)))) (v : RPH.Place K)
    (I : Fin l → ℕ) :
    LocallySmall (placeOf f v) m (fun n => powProduct (atU f P z (m n) v) I) := by
  have hu (j : Fin l) :
      LocallySmall (placeOf f v) m (fun n => atU f P z (m n) v j ^ I j) := by
    have h := Sublinear.const_mul (local_round f v z hm he (P.pick j)) (I j : ℝ)
    simp only [LocallySmall,atU,atZ,map_pow,Real.posLog_pow]
    simpa only [← neg_sub (z _ _ : K),map_neg_eq_map] using h
  have hs (s : Finset (Fin l)) : LocallySmall (placeOf f v) m
      (fun n => ∏ j ∈ s, atU f P z (m n) v j ^ I j) := by
    induction s using Finset.induction_on with
    | empty => simp [LocallySmall,Sublinear]
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact local_product (hu i) ih
  exact hs _

theorem local_upper (st : FixedST K) (P : Split (f.W c) p l)
    (hm : StrictMono m) (z : ℕ → Fin k → ℤ)
    (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c)))) (v : RPH.Place K)
    (w : Moving.Place S) (hw : absolute w = placeOf f v) (i : Index f.s l) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, localLog w (mon (atT f (m n)) (atU f P z (m n) v) i) / (m n : ℝ)
      ≤ localLog w (f.value i.1) + ε := by
  have hs := translated_small f P hm z he v i.2
  rw [← hw] at hs
  have hs' := Sublinear.const_mul hs (weight w / (Module.finrank ℚ K:ℝ))
  have hp : 0 < weight w := by
    cases w with
    | inl z => change 0 < (z.mult:ℝ); exact_mod_cast InfinitePlace.mult_pos (w := z)
    | inr => exact zero_lt_one
  have hd : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  filter_upwards [hs'.eventually (gt_mem_nhds hε), hm.tendsto_atTop.eventually
    (eventually_gt_atTop 0),eventually_all.mpr (translated_nonzero f st P hm z he v)] with n hn hm' hx
  have hz : powProduct (atU f P z (m n) v) i.2 ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun j _ => pow_ne_zero _ (hx j))
  rw [mon,atT,localLog_mul w (pow_ne_zero _ (value_ne f _)) hz,local_pow,add_div,
    mul_div_cancel_left₀ _ (by exact_mod_cast hm'.ne' : (m n:ℝ) ≠ 0)]
  apply add_le_add le_rfl
  refine le_trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) hn.le
  rw [localLog,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg hp.le hd.le)

end RPH.GenericBounds
