module

public import RPH.LocalSmall
public import RPH.GenericLocal
public import RPH.Small

@[expose] public section


/-! The linear-in-free-coordinates case. The Laurent part and the
coefficients of the free coordinates may both move. -/
noncomputable section
open NumberField Height Filter Module RPH.Moving RPH.GenericWeights RPH.GenericLocal RPH.Projection
open scoped Classical Topology
namespace RPH.GenericLinear
variable {k d l : ℕ} {K : Type} [Field K] [NumberField K] {a : ℕ → Fin k → ℝ}
    (f : LocalFrame a K) {m : ℕ → ℕ} {c : ℕ}

def placeOf (v : RPH.Place K) : AbsoluteValue K ℝ :=
  match v with
  | .inl σ => (InfinitePlace.mk (f.incl.toRingHom.comp σ.toRingEquiv.toRingHom)).val
  | .inr p => (FinitePlace.mk p).val

theorem represents (v : RPH.Place K) :
    ∃ (S : Finset (FinitePlace K)) (w : Moving.Place S), absolute w = placeOf f v := by
  cases v with
  | inl σ =>
    exact ⟨∅,.inl (InfinitePlace.mk (f.incl.toRingHom.comp σ.toRingEquiv.toRingHom)),rfl⟩
  | inr p => exact ⟨{FinitePlace.mk p},.inr ⟨FinitePlace.mk p,Finset.mem_singleton_self _⟩,rfl⟩

theorem positive_growth {v : RPH.Place K} {x : K} (h : grows f.incl v x) :
    1 < placeOf f v x := by
  cases v with
  | inl => exact h
  | inr p =>
    change 1 < FinitePlace.mk p x
    rw [FinitePlace.mk_apply,FinitePlace.norm_embedding']
    have hu := WithZeroMulInt.toNNReal_strictMono (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal p)
      (show 1 < p.valuation K x from h)
    simpa using hu

theorem local_height (v : RPH.Place K) {y : ℕ → K}
    (hh : Sublinear m (fun n => logHeight₁ (y n))) :
    LocallySmall (placeOf f v) m y := by
  obtain ⟨S,w,hw⟩ := represents f v
  rw [← hw]
  have hp : 1 ≤ weight w := by
    cases w with
    | inl z => change 1 ≤ (z.mult:ℝ); exact_mod_cast Nat.one_le_of_lt (InfinitePlace.mult_pos (w := z))
    | inr => exact le_rfl
  have hd : (0:ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  apply hh.mono (fun n => Real.posLog_nonneg)
  intro n
  by_cases hn : y n = 0
  · simp [hn]
  have h := (le_abs_self _).trans (abs_local_le w hn)
  rw [localLog,div_le_div_iff_of_pos_right hd] at h
  apply max_le (by positivity)
  by_cases h0 : 0 ≤ Real.log (absolute w (y n))
  · exact (le_mul_of_one_le_left h0 hp).trans h
  · exact (le_of_not_ge h0).trans (by positivity)

omit [NumberField K] in
theorem local_product {v : AbsoluteValue K ℝ} {y z : ℕ → K}
    (hy : LocallySmall v m y) (hz : LocallySmall v m z) :
    LocallySmall v m (fun n => y n * z n) := by
  apply (Sublinear.add hy hz).mono (fun _ => Real.posLog_nonneg)
  intro n
  rw [map_mul]
  exact Real.posLog_mul

omit [NumberField K] in
theorem local_sum {v : AbsoluteValue K ℝ} (hm : StrictMono m) {ι : Type}
    (T : Finset ι) (y : ι → ℕ → K) (hy : ∀ j, LocallySmall v m (y j)) :
    LocallySmall v m (fun n => ∑ j ∈ T, y j n) := by
  induction T using Finset.induction_on with
  | empty => simp [LocallySmall,Sublinear]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    apply (((sublinear_const hm (Real.log 2)).add (hy i)).add ih).mono (fun _ => Real.posLog_nonneg)
    intro n
    exact (Real.posLog_le_posLog (neg_one_lt_zero.le.trans (v.nonneg _))
      (map_add_le_add v _ _)).trans Real.posLog_add

theorem local_round (v : RPH.Place K) (z : ℕ → Fin k → ℤ) (hm : StrictMono m)
    (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c)))) (j : Fin k) :
    LocallySmall (placeOf f v) m (fun n =>
      ((∑ u ∈ f.support, f.value u ^ m n • f.coeff c v (f.value u)) j -
        (z (f.M*m n+c) j : K))) := by
  cases v with
  | inl σ =>
    apply (Small.rescale f.pos hm.tendsto_atTop (fun _ => logErrorAt_nonneg _ _ _) he).mono
      (fun _ => Real.posLog_nonneg)
    intro n
    let t := f.M*m n+c
    simp only [f.chart_sum]
    change Real.posLog ‖f.incl (σ (σ.symm (f.center t j) - (z t j : K)))‖ ≤ logErrorAt a t (z t)
    rw [map_sub,map_intCast,σ.apply_symm_apply,map_sub,map_intCast,f.lift_center,norm_sub_rev]
    have h : |(z t j : ℝ) - a t j| ≤ errorSizeAt a t (z t) := Finset.le_sup'
      (fun u : Option (Fin k) => u.elim 1 (fun i => |(z t i : ℝ) - a t i|))
      (Finset.mem_univ (some j))
    have h' := Real.posLog_le_posLog (neg_one_lt_zero.le.trans (abs_nonneg _)) h
    rw [Real.posLog_eq_log ((one_le_errorSizeAt a t (z t)).trans (le_abs_self _))] at h'
    rw [← Complex.ofReal_intCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact h'
  | inr p =>
    have h (n) : Real.posLog (placeOf f (.inr p) ((z (f.M*m n+c) j : K))) = 0 := by
      let v : FinitePlace K := FinitePlace.mk p
      have hv : IsNonarchimedean v.val := fun x y => v.add_le x y
      rw [Real.posLog_eq_zero_iff,abs_of_nonneg ((placeOf f (.inr p)).nonneg _)]
      exact hv.apply_intCast_le_one (map_zero_le v.val 1) (map_one v.val) (map_neg_eq_map v.val)
    simpa [LocallySmall,LocalFrame.coeff,h] using (sublinear_const hm 0)

theorem chart_extend (v : RPH.Place K) (T : Finset (Fin f.s → ℤ)) (ht : f.support ⊆ T)
    (c n : ℕ) :
    ∑ u ∈ T, f.value u ^ n • f.coeff c v (f.value u) =
    ∑ u ∈ f.support, f.value u ^ n • f.coeff c v (f.value u) := by
  symm
  apply Finset.sum_subset ht
  intro i _ hi
  have h : f.coeff c v (f.value i) = 0 := by
    by_contra hn
    obtain ⟨j,hj,he⟩ := support_of_chart f hn
    exact hi (f.value_injective he ▸ hj)
  rw [h,smul_zero]

def pairing (y : Fin l → K) : (Fin l → K) →ₗ[K] K :=
  ∑ j, y j • LinearMap.proj j

omit [NumberField K] in
theorem pairing_apply (y u : Fin l → K) :
    pairing y u = ∑ j, y j * u j := by simp [pairing,LinearMap.sum_apply]

omit [NumberField K] in
theorem pairing_single (y : Fin l → K) (i : Fin l) :
    pairing y (Pi.single i 1) = y i := by
  rw [pairing_apply,Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem coefficient_height (hm : StrictMono m) (y : ℕ → Fin l → K)
    (hy : ∀ j, Sublinear m (fun n => logHeight₁ (y n j)))
    (x : Fin l → K) (b : ℕ → K) (hb : Sublinear m (fun n => logHeight₁ (b n))) :
    Sublinear m (fun n => logHeight₁ (b n + pairing (y n) x)) := by
  have h (i) : Sublinear m (fun n => logHeight₁ (y n i * x i)) :=
    ((hy i).add (sublinear_const hm _)).mono (fun _ => by positivity)
      (fun n => logHeight₁_mul_le _ _)
  have hs : Sublinear m (fun n => ∑ i, logHeight₁ (y n i * x i)) := by
    unfold Sublinear at *
    simpa [Finset.sum_div] using tendsto_finsetSum Finset.univ (fun i _ => h i)
  have hh : Sublinear m (fun n => logHeight₁ (pairing (y n) x)) := by
    simp only [pairing_apply]
    exact ((sublinear_const hm _).add hs).mono (fun _ => by positivity)
      (fun n => logHeight₁_sum_le _ _)
  exact (((sublinear_const hm _).add hb).add hh).mono (fun _ => by positivity)
    (fun n => logHeight₁_add_le _ _)

def pickedChart (P : Split (f.W c) d l) (v : RPH.Place K) (i : Fin f.s → ℤ) :=
  fun j => f.coeff c v (f.value i) (P.pick j)

theorem translate (P : Split (f.W c) d l) (v : RPH.Place K)
    (T : Finset (Fin f.s → ℤ)) (ht : f.support ⊆ T) (n : ℕ)
    (z : Fin k → ℤ) (y : Fin l → K) (b : (Fin f.s → ℤ) → K)
    (h : ∑ u ∈ T, b u * f.value u ^ n + ∑ j, y j * (z (P.pick j) : K) = 0) :
    ∑ u ∈ T, (b u + pairing y (pickedChart f P v u)) * f.value u ^ n =
      ∑ j, y j * ((∑ u ∈ f.support, f.value u ^ n • f.coeff c v (f.value u)) (P.pick j)
        - (z (P.pick j) : K)) := by
  rw [← chart_extend f v T ht]
  simp only [pairing_apply,add_mul,Finset.sum_add_distrib,Finset.sum_mul,mul_sub,
    Finset.sum_sub_distrib,Finset.sum_apply,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
  rw [eq_neg_of_add_eq_zero_left h,neg_add_eq_sub,Finset.sum_comm (s := T)]
  exact congrArg (· - ∑ j, y j * (z (P.pick j) : K)) (Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun u _ => by simp only [pickedChart];ring)


theorem vanishing_rows (st : FixedST K) (P : Split (f.W c) d l) (hm : StrictMono m)
    (z : ℕ → Fin k → ℤ) (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c))))
    (T : Finset (Fin f.s → ℤ)) (ht : f.support ⊆ T)
    (b : (Fin f.s → ℤ) → ℕ → K) (hb : ∀ i ∈ T, Sublinear m (fun n => logHeight₁ (b i n)))
    (y : ℕ → Fin l → K) (hy : ∀ j, Sublinear m (fun n => logHeight₁ (y n j)))
    (hrel : ∀ᶠ n in atTop, ∑ u ∈ T, b u n * f.value u ^ m n +
      ∑ j, y n j * (z (f.M*m n+c) (P.pick j) : K) = 0) :
    ∀ᶠ n in atTop, y n = 0 := by
  have hcoeff (v : RPH.Place K) (i : ↥f.support) (hi : grows f.incl v (f.value i)) :
      ∀ᶠ n in atTop, b i n + pairing (y n) (free_chart f K P v i) = 0 := by
    have eq : free_chart f K P v i = pickedChart f P v i := by
      funext j
      simp [free_chart,pickedChart]
    rw [eq]
    obtain ⟨S,w,hw⟩ := represents f v
    apply growing_zero f st hm.tendsto_atTop T
      (fun u n => b u n + pairing (y n) (pickedChart f P v u))
      (fun u hu => coefficient_height hm y hy _ _ (hb u hu)) w _ _ (ht i.property)
      (hw ▸ positive_growth f hi)
    rw [hw]
    let R (j : Fin l) (n : ℕ) :=
      ((∑ u ∈ f.support, f.value u ^ m n • f.coeff c v (f.value u)) (P.pick j)
        - (z (f.M*m n+c) (P.pick j) : K))
    have hlocal : LocallySmall (placeOf f v) m (fun n => ∑ j, y n j * R j n) :=
      local_sum hm Finset.univ (fun j n => y n j * R j n)
        (fun j => local_product (local_height f v (hy j)) (local_round f v z hm he (P.pick j)))
    apply Tendsto.congr' _ hlocal
    filter_upwards [hrel] with n hn
    rw [translate f P v T ht (m n) (z (f.M*m n+c)) (y n) (fun u => b u n) hn]
  have hz (x : Fin l → K) : ∀ᶠ n in atTop, pairing (y n) x = 0 := by
    have h : x ∈ Submodule.span K {p | ∃ (u : ↥f.support) (v w : RPH.Place K),
      grows f.incl v (f.value u) ∧ grows f.incl w (f.value u) ∧
        p = free_chart f K P v u - free_chart f K P w u} := by
      rw [free_span]; exact Submodule.mem_top
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u,v,w,hv,hw,rfl⟩ := hx
      filter_upwards [hcoeff v u hv,hcoeff w u hw] with n h₁ h₂
      rw [map_sub,sub_eq_zero]
      exact add_left_cancel (h₁.trans h₂.symm)
    | zero => simp
    | add x z _ _ hx hz =>
      filter_upwards [hx,hz] with n hx hz
      rw [map_add,hx,hz,zero_add]
    | smul a x _ hx =>
      filter_upwards [hx] with n hx
      rw [map_smul,hx,smul_zero]
  filter_upwards [eventually_all.mpr (fun j : Fin l => hz (Pi.single j 1))] with n hn
  exact funext fun i => (pairing_single _ _).symm.trans (hn i)

theorem linear_nonzero (st : FixedST K) (P : Split (f.W c) d l) (hm : StrictMono m)
    (z : ℕ → Fin k → ℤ) (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c))))
    (T : Finset (Fin f.s → ℤ))
    (b : (Fin f.s → ℤ) → ℕ → K) (hb : ∀ i ∈ T, Sublinear m (fun n => logHeight₁ (b i n)))
    (y : ℕ → Fin l → K) (hy : ∀ j, Sublinear m (fun n => logHeight₁ (y n j)))
    (hn : ∀ᶠ n in atTop, y n ≠ 0) :
    ∀ᶠ n in atTop, ∑ u ∈ T, b u n * f.value u ^ m n +
      ∑ j, y n j * (z (f.M*m n+c) (P.pick j) : K) ≠ 0 := by
  by_contra hbad
  obtain ⟨r,hr,heq⟩ := extraction_of_frequently_atTop (not_eventually.mp hbad)
  let B := fun u n => if u ∈ T then b u (r n) else 0
  have hB (i) (_ : i ∈ T ∪ f.support) : Sublinear (m ∘ r) (fun n => logHeight₁ (B i n)) := by
    by_cases h : i ∈ T
    · simpa only [B,h,ite_true,Function.comp_def] using (hb i h).restrict hr
    · simp [B,h,Sublinear]
  have hrel : ∀ᶠ n in atTop, ∑ u ∈ T ∪ f.support, B u n * f.value u ^ (m ∘ r) n +
      ∑ j, y (r n) j * (z (f.M*(m ∘ r) n+c) (P.pick j) : K) = 0 := by
    refine Eventually.of_forall fun n => ?_
    have em : ∑ u ∈ T, B u n * f.value u ^ (m ∘ r) n =
        ∑ u ∈ T ∪ f.support, B u n * f.value u ^ (m ∘ r) n :=
      Finset.sum_subset Finset.subset_union_left (fun j _ h => by simp [B,h])
    rw [← em, Finset.sum_congr rfl (fun i (hi : i ∈ T) =>
      show B i n * f.value i ^ (m ∘ r) n = b i (r n) * f.value i ^ (m ∘ r) n by simp [B,hi])]
    exact not_not.mp (heq n)
  have hz := vanishing_rows f st P (hm.comp hr) z (he.restrict hr) _
    Finset.subset_union_right B hB (y ∘ r) (fun j => (hy j).restrict hr) hrel
  obtain ⟨n,h₁,h₂⟩ := (hz.and (hr.tendsto_atTop.eventually hn)).exists
  exact h₂ h₁

end RPH.GenericLinear
