import RPH.Projection
import RPH.Moving

/-! Local character weights and the free-coordinate projection. -/
noncomputable section
open NumberField Height Filter Module RPH.Projection RPH.Moving
open scoped Classical Topology
namespace RPH.GenericWeights

variable {k d l : ℕ} {K : Type} [Field K] [NumberField K] {a : Fin k → ℝ}
    (f : Frame a K) {S : Finset (FinitePlace K)} {c : ℕ}

theorem value_ne (u : Fin f.s → ℤ) : f.value u ≠ 0 :=
  (f.g (Multiplicative.ofAdd u)).ne_zero

theorem free_characters (u v : Fin f.s → ℤ) (n : ℕ) (hn : 0 < n)
    (h : (f.value u / f.value v) ^ n = 1) : u = v := by
  rw [div_pow,div_eq_one_iff_eq (pow_ne_zero n (value_ne f v))] at h
  have hv : ∀ z, f.value (n • z) = f.value z ^ n := by
    intro z
    rw [Frame.value,ofAdd_nsmul,map_pow]
    rfl
  rw [← hv,← hv] at h
  exact nsmul_right_injective hn.ne' (f.value_injective h)

theorem product_formula {x : K} (hx : x ≠ 0)
    (hs : ∀ v ∉ S, v.val x = 1) : ∑ v : Moving.Place S, localLog v x = 0 := by
  let z := fun _ : Unit => x
  have hz : z ≠ 0 := fun h => hx (congrFun h ())
  have he : outside S z = 0 := by
    unfold outside
    rw [finsum_eq_sum_of_support_subset _ (s := S),sub_self]
    intro v hv
    by_contra hn
    exact hv (by simp [supNorm,z,hs v hn])
  have h := height_split S hz
  rw [logHeight_eq_zero_of_subsingleton,he,add_zero,localSum_eq] at h
  simp only [supNorm,z,ciSup_const] at h
  simp [localLog,← Finset.sum_div,← h]

theorem absolute_of_log {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (v : Moving.Place S)
    (h : localLog v x = localLog v y) : absolute v x = absolute v y := by
  have hw : weight v ≠ 0 := by
    cases v with
    | inl w => change (w.mult:ℝ) ≠ 0; exact_mod_cast InfinitePlace.mult_ne_zero (w := w)
    | inr w => exact one_ne_zero
  have hd : (finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
  exact Real.log_injOn_pos ((absolute v).pos hx) ((absolute v).pos hy)
    (mul_left_cancel₀ hw ((div_left_inj' hd).mp h))

theorem character_eq {u v : Fin f.s → ℤ}
    (hu : ∀ w ∉ S, w.val (f.value u) = 1)
    (hv : ∀ w ∉ S, w.val (f.value v) = 1)
    (hle : ∀ w : Moving.Place S, localLog w (f.value u) ≤ localLog w (f.value v)) : u = v := by
  have he := balanced_eq hle (product_formula (value_ne f u) hu) (product_formula (value_ne f v) hv)
  have h (w) := absolute_of_log (value_ne f u) (value_ne f v) w (congrFun he w)
  apply character_eq_of_places _ (value_ne f) (free_characters f)
  · exact fun w => h (.inl w)
  · intro w
    by_cases hw : w ∈ S
    · exact h (.inr ⟨w,hw⟩)
    · exact (hu w hw).trans (hv w hw).symm

theorem local_pow (v : Moving.Place S) (x : K) (n : ℕ) :
    localLog v (x^n) = n * localLog v x := by
  rw [localLog,map_pow,Real.log_pow,localLog]
  ring

theorem local_limit (v : Moving.Place S) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {y : ℕ → K} (hy : ∀ᶠ n : ℕ in atTop, y n ≠ 0)
    (hh : Sublinear m (fun n => logHeight₁ (y n))) {x : K} (hx : x ≠ 0) :
    Tendsto (fun n => localLog v (y n * x ^ m n) / (m n:ℝ)) atTop (𝓝 (localLog v x)) := by
  have h := local_small v hy hh
  unfold Sublinear at h
  have h' := h.add_const (localLog v x)
  rw [zero_add] at h'
  apply h'.congr'
  filter_upwards [hm.eventually (eventually_gt_atTop 0),hy] with n hn hn'
  rw [localLog_mul v hn' (pow_ne_zero _ hx),local_pow,add_div,
    mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne' : (m n:ℝ) ≠ 0)]

theorem support_of_chart {v : RPH.Place K} {x : K}
    (h : chart f.b f.M c v x ≠ 0) : ∃ u ∈ f.support, f.value u = x := by
  cases v with
  | inr => exact (h rfl).elim
  | inl σ =>
    have : ∃ i, σ x = f.b i ^ f.M := by
      by_contra! hn
      exact h (by funext i; simp [chart,hn i])
    obtain ⟨i,hi⟩ := this
    obtain ⟨u,hu,he⟩ := f.covers σ.symm i
    exact ⟨u,hu,he.trans (by simp [← hi])⟩

def free_chart (E : Type) [Field E] [Algebra K E] (P : Split (f.W c) d l)
    (v : RPH.Place K) (u : ↥f.support) : Fin l → E :=
  fun i => algebraMap K E (chart f.b f.M c v (f.value u) (P.pick i))

theorem free_span (E : Type) [Field E] [Algebra K E] (P : Split (f.W c) d l) :
    Submodule.span E {y | ∃ (u : ↥f.support) (v w : RPH.Place K),
      grows f.incl v (f.value u) ∧ grows f.incl w (f.value u) ∧
        y = free_chart f E P v u - free_chart f E P w u} = ⊤ := by
  let Y := Submodule.span E {y | ∃ (u : ↥f.support) (v w : RPH.Place K),
      grows f.incl v (f.value u) ∧ grows f.incl w (f.value u) ∧
        y = free_chart f E P v u - free_chart f E P w u}
  let J : (Fin k → K) →ₗ[K] (Fin l → E) :=
    { toFun := fun x i => algebraMap K E (x (P.pick i))
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp [Algebra.smul_def] }
  have hs (x : Fin k → K) (hx : x ∈ f.W c) : J x ∈ Y := by
    have hh : f.W c ≤ (Y.restrictScalars K).comap J := by
      rw [Frame.W,differences,Submodule.span_le]
      rintro _ ⟨x,v,w,hv,hw,rfl⟩
      by_cases hu : ∃ u ∈ f.support, f.value u = x
      · obtain ⟨u,hu,rfl⟩ := hu
        change J _ ∈ Y
        rw [map_sub]
        exact Submodule.subset_span ⟨⟨u,hu⟩,v,w,hv,hw,rfl⟩
      · have h (v : RPH.Place K) : chart f.b f.M c v x = 0 := by
          by_contra hn
          exact hu (support_of_chart f hn)
        rw [h,h,sub_zero]
        exact Submodule.zero_mem _
    exact hh hx
  apply top_unique
  rw [← (Pi.basisFun E (Fin l)).span_eq,Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  obtain ⟨x,hx⟩ := P.restrict.2 (Pi.single i 1)
  have he : J x = Pi.basisFun E (Fin l) i := by
    funext j
    have h : x.val (P.pick j) = (Pi.single i 1 : Fin l → K) j := congrFun hx j
    change algebraMap K E (x.val (P.pick j)) = _
    simp [h,Pi.basisFun_apply,Pi.single_apply,apply_ite (algebraMap K E)]
  exact he ▸ hs _ x.property

end RPH.GenericWeights
