module

public import RPH.Projection
public import RPH.Limits
public import RPH.CoefficientBounds

@[expose] public section


/-! Rational shifts along a residue class, including the empty tuple. -/
noncomputable section
open NumberField Height Filter RPH.Projection
open scoped Classical Topology
namespace RPH.Small
variable {k d l : ℕ} {K : Type} [Field K] [NumberField K]

theorem denominator {q : ℕ → ℚ} (h : clearable (fun n => algebraMap ℚ K (q n))) :
    ∃ D : ℤ, D ≠ 0 ∧ ∀ n, ∃ y : ℤ, (y : ℚ) = (D : ℚ) * q n := by
  obtain ⟨d,hd,_,hi⟩ := h
  have ha : IsAlgebraic ℤ d⁻¹ := (IsFractionRing.isAlgebraic_iff ℤ _ _).mpr (.of_finite ℚ _)
  obtain ⟨D,hD,hc⟩ := ha.exists_integral_multiple
  refine ⟨D,hD,fun n => ?_⟩
  have ht := hc.mul (hi n)
  rw [zsmul_eq_mul,mul_assoc,inv_mul_cancel_left₀ hd] at ht
  have hz : IsIntegral ℤ ((D : ℚ) * q n) := by
    apply (isIntegral_ratCast_iff (K := K)).mp
    simpa using ht
  simpa using IsIntegrallyClosed.isIntegral_iff.mp hz

theorem int_height (y : ℤ) :
    logHeight₁ (y : ℚ) = Real.log (max |(y : ℝ)| 1) := by
  rw [Rat.logHeight₁_eq_log_max,Rat.num_intCast,Rat.den_intCast,Nat.cast_max,Nat.cast_one]
  simp

theorem rational_bound {q : ℕ → ℚ} {r : ℕ → ℝ}
    (hd : ∃ D : ℤ, D ≠ 0 ∧ ∀ n, ∃ y : ℤ, (y : ℚ) = (D : ℚ) * q n)
    (hr : ∀ n, 1 ≤ r n) (hb : ∃ C : ℝ, ∀ n, |(q n : ℝ)| ≤ C * r n) :
    ∃ B : ℝ, ∀ n, logHeight₁ (q n) ≤ B + Real.log (r n) := by
  obtain ⟨D,hD,hd⟩ := hd
  obtain ⟨C,hb⟩ := hb
  let A := max (|(D : ℝ)| * C) 1
  have hA : 1 ≤ A := le_max_right _ _
  refine ⟨logHeight₁ (D : ℚ) + Real.log A,fun n => ?_⟩
  obtain ⟨y,hy⟩ := hd n
  have hy' : (y : ℝ) = (D : ℝ) * (q n : ℝ) := by exact_mod_cast congrArg Rat.cast (α := ℚ) (β := ℝ) hy
  have hr' : 0 < r n := zero_lt_one.trans_le (hr n)
  have h : max |(y : ℝ)| 1 ≤ A * r n := by
    apply max_le
    · rw [hy',abs_mul]
      exact (mul_le_mul_of_nonneg_left (hb n) (abs_nonneg _)).trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hr'.le)
    · exact one_le_mul_of_one_le_of_one_le hA (hr n)
  have he : (D : ℚ)⁻¹ * (y : ℚ) = q n := by
    rw [hy,inv_mul_cancel_left₀ (by exact_mod_cast hD : (D : ℚ) ≠ 0)]
  conv_lhs => rw [← he]
  apply (logHeight₁_mul_le _ _).trans
  rw [logHeight₁_inv,int_height y,add_assoc,← Real.log_mul (zero_lt_one.trans_le hA).ne' hr'.ne']
  exact add_le_add_right (Real.log_le_log (lt_max_of_lt_right zero_lt_one) h) _

variable {a : Fin k → ℝ} (f : Frame a K)
  {π : (Fin k → K) →ₗ[K] (Fin d → K)} {c : ℕ}

theorem rational_finite (hk : LinearMap.ker π = f.W c) (hp : Frame.RationalProjection π)
    {z : ℕ → Fin k → ℤ} (hz : BoundedRounding a z) :
    (Set.range (rationalShift f hk hp z)).Finite := by
  let e (x : Fin d → ℚ) := fun j => algebraMap ℚ K (x j)
  have hi : Function.Injective e := by
    intro x y h
    exact funext fun j => (algebraMap ℚ K).injective (congrFun h j)
  apply Set.Finite.of_finite_image (f := e) _ hi.injOn
  apply (f.finite_shifts π hk hz).subset
  rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
  exact ⟨n,funext fun j => (rationalShift_eq f hk hp z n j).symm⟩

theorem shift_norm (hk : LinearMap.ker π = f.W c) (i : Fin d) :
    ∃ C : ℝ, ∀ (z : ℕ → Fin k → ℤ) (n : ℕ),
      ‖f.incl (f.shift π c z n i)‖ ≤ C * errorSize a (f.M*n+c) (z (f.M*n+c)) := by
  let σ := AlgEquiv.refl (R := ℚ) (A₁ := K)
  let b (u : Fin f.s → ℤ) :=
    (π (chart f.b f.M c (.inl σ) (f.value u)) - f.projected π c u) i
  let p (j : Fin k) := π (Pi.single j 1) i
  refine ⟨(∑ j, ‖f.incl (p j)‖) + ∑ u ∈ f.support, ‖f.incl (b u)‖,fun z n => ?_⟩
  let m := f.M*n+c
  let R := errorSize a m (z m)
  have hr : 1 ≤ R := one_le_errorSize _ _ _
  have e (j : Fin k) : ‖f.incl ((z m j : K) - σ.symm (f.b j ^ m))‖ ≤ R := by
    change ‖f.incl ((z m j : K) - f.b j ^ m)‖ ≤ R
    rw [map_sub,map_intCast,map_pow,f.lift]
    have h : |(z m j : ℝ) - a j ^ m| ≤ R := Finset.le_sup'
      (fun t : Option (Fin k) => t.elim 1 (fun i => |(z m i : ℝ) - a i ^ m|))
      (Finset.mem_univ (some j))
    simpa using (show ‖(((z m j : ℝ) - a j ^ m : ℝ) : ℂ)‖ ≤ R by
      rw [Complex.norm_real]; exact h)
  rw [f.shiftsplit π c z σ,Pi.add_apply,map_add,add_mul]
  apply (norm_add_le ..).trans
  apply add_le_add
  · rw [pi_coordinates,map_sum,Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [map_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (e j) (norm_nonneg _)
  · rw [Finset.sum_apply,map_sum,Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
    change ‖f.incl (f.value u ^ n * b u)‖ ≤ ‖f.incl (b u)‖ * R
    by_cases hu : grows f.incl (.inl σ) (f.value u)
    · simp [b,f.projected_eq π c hk u hu]
    · have h : ‖f.incl (f.value u)‖ ≤ 1 := le_of_not_gt hu
      rw [map_mul,map_pow,norm_mul,norm_pow,mul_comm]
      exact mul_le_mul_of_nonneg_left ((pow_le_one₀ (norm_nonneg _) h).trans hr) (norm_nonneg _)

theorem shift_height_bound (hk : LinearMap.ker π = f.W c) (hp : Frame.RationalProjection π)
    (z : ℕ → Fin k → ℤ) (i : Fin d) :
    ∃ B : ℝ, ∀ n, logHeight₁ (rationalShift f hk hp z n i) ≤
      B + logError a (f.M*n+c) (z (f.M*n+c)) := by
  have h : clearable (fun n => algebraMap ℚ K (rationalShift f hk hp z n i)) := by
    simp only [rationalShift_eq]
    exact f.shift_clearable π hk z i
  apply rational_bound (denominator h) (fun _ => one_le_errorSize _ _ _)
  obtain ⟨C,hC⟩ := shift_norm f hk i
  refine ⟨C,fun n => ?_⟩
  have hb := hC z n
  rw [← rationalShift_eq f hk hp z n i,AlgHom.commutes] at hb
  simpa using hb

theorem rescale {M c : ℕ} (hM : 0 < M) {u : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    {x : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n)
    (hs : Sublinear (fun n => M*u n+c) x) : Sublinear u x := by
  have hb : Tendsto (fun j => ((M:ℝ)+c) * (x j / ((M*u j+c : ℕ):ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (Tendsto.const_mul ((M:ℝ)+c) hs)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
  · exact Eventually.of_forall fun j => div_nonneg (hx j) (Nat.cast_nonneg _)
  · filter_upwards [hu.eventually (eventually_ge_atTop 1)] with j hj
    have hu' : (1:ℝ) ≤ u j := by exact_mod_cast hj
    have hpos : 0 < (u j : ℝ) := zero_lt_one.trans_le hu'
    have hle : (M:ℝ)*u j+c ≤ ((M:ℝ)+c)*u j := by
      rw [add_mul]
      exact add_le_add_right (le_mul_of_one_le_right (Nat.cast_nonneg _) hu') _
    simp only [Nat.cast_add,Nat.cast_mul]
    rw [← mul_div_assoc]
    have hn : 0 < (M:ℝ)*u j+c := by positivity
    rw [div_le_div_iff₀ hpos hn]
    exact (mul_le_mul_of_nonneg_left hle (hx j)).trans_eq (by ring)

theorem shift_height (hk : LinearMap.ker π = f.W c) (hp : Frame.RationalProjection π)
    (z : ℕ → Fin k → ℤ) {u : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    (he : Sublinear (fun n => f.M*u n+c)
      (fun n => logError a (f.M*u n+c) (z (f.M*u n+c)))) (i : Fin d) :
    Sublinear u (fun n => logHeight₁ (rationalShift f hk hp z (u n) i)) := by
  obtain ⟨B,hB⟩ := shift_height_bound f hk hp z i
  have h : Sublinear u (fun _ => B) := (tendsto_const_nhds (x := B)).div_atTop
    (tendsto_natCast_atTop_atTop.comp hu)
  apply (h.add (rescale f.pos hu (fun _ => logError_nonneg _ _ _) he)).mono
  · intro n
    positivity
  · exact fun n => hB (u n)

theorem tuple_height {F ι : Type} [Field F] [NumberField F] [Fintype ι]
    {u : ℕ → ℕ} (x : ℕ → ι → F)
    (h : ∀ i, Sublinear u (fun n => logHeight₁ (x n i))) :
    Sublinear u (fun n => logHeight (x n)) := by
  have hs : Sublinear u (fun n => ∑ i, logHeight₁ (x n i)) := by
    unfold Sublinear at *
    simpa [Finset.sum_div] using tendsto_finsetSum Finset.univ (fun i _ => h i)
  exact hs.mono (fun _ => logHeight_nonneg _) (fun _ => Bounds.tuple_bound _)

theorem small (hk : LinearMap.ker π = f.W c) (hp : Frame.RationalProjection π)
    (z : ℕ → Fin k → ℤ) {u : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    (he : Sublinear (fun n => f.M*u n+c)
      (fun n => logError a (f.M*u n+c) (z (f.M*u n+c)))) :
    Sublinear u (fun n => logHeight
      (fun j : Option (Fin d) => j.elim 1 (rationalShift f hk hp z (u n)))) := by
  apply tuple_height
  rintro (_|i)
  · simp [Sublinear]
  · exact shift_height f hk hp z hu he i


theorem int_cast_height (K : Type) [Field K] [NumberField K] (y : ℤ) :
    logHeight₁ (y : K) = (Module.finrank ℚ K:ℝ) * logHeight₁ (y : ℚ) := by
  have hf (v : FinitePlace K) : Real.posLog (v (y : K)) = 0 := by
    have h : IsNonarchimedean v.val := fun x z => v.add_le x z
    rw [Real.posLog_eq_zero_iff,abs_of_nonneg (show 0 ≤ v (y : K) from v.val.nonneg _)]
    exact h.apply_intCast_le_one (map_zero_le v.val 1) (map_one v.val) (map_neg_eq_map v.val)
  rw [NumberField.logHeight₁_eq,int_height]
  simp only [hf,finsum_zero,add_zero,InfinitePlace.map_intCast,← Finset.sum_mul,
    ← Nat.cast_sum,InfinitePlace.sum_mult_eq,Real.posLog_eq_log_max_one (norm_nonneg _)]
  simp [Int.norm_eq_abs,max_comm]

theorem shift_field (hk : LinearMap.ker π = f.W c) (hp : Frame.RationalProjection π)
    (z : ℕ → Fin k → ℤ) {u : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    (he : Sublinear (fun n => f.M*u n+c)
      (fun n => logError a (f.M*u n+c) (z (f.M*u n+c)))) (i : Fin d) :
    Sublinear u (fun n => logHeight₁ (f.shift π c z (u n) i)) := by
  let q := fun n => rationalShift f hk hp z n i
  have h : clearable (fun n => algebraMap ℚ K (q n)) := by
    simp only [q,rationalShift_eq]
    exact f.shift_clearable π hk z i
  obtain ⟨D,hD,hq⟩ := denominator h
  have hconst (x : ℝ) : Sublinear u (fun _ => x) := (tendsto_const_nhds (x := x)).div_atTop
    (tendsto_natCast_atTop_atTop.comp hu)
  have ht := (hconst (logHeight₁ (D : ℚ))).add (shift_height f hk hp z hu he i)
  apply ((hconst (logHeight₁ (D : K))).add (ht.const_mul (Module.finrank ℚ K))).mono
  · intro n; positivity
  · intro n
    obtain ⟨y,hy⟩ := hq (u n)
    have hh : (D : K)⁻¹ * (y : K) = f.shift π c z (u n) i := by
      rw [← rationalShift_eq f hk hp z (u n) i, ← map_intCast (algebraMap ℚ K) y,
        hy,map_mul,map_intCast,inv_mul_cancel_left₀ (by exact_mod_cast hD : (D:K) ≠ 0)]
    rw [← hh]
    apply (logHeight₁_mul_le _ _).trans
    rw [logHeight₁_inv,int_cast_height K y,hy]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (logHeight₁_mul_le _ _) (by positivity))

theorem good_coordinates {c : ℕ} (hg : f.GoodAt c) :
    ∃ d l, d + l = k ∧ Module.finrank K (f.W c) = l ∧
      ∃ P : Split (f.W c) d l, Geometric (f.pullback P.π c) ∧
        ∀ (z : ℕ → Fin k → ℤ) (u : ℕ → ℕ), Tendsto u atTop atTop →
        Sublinear (fun n => f.M*u n+c) (fun n => logError a (f.M*u n+c) (z (f.M*u n+c))) →
        Sublinear u (fun n => logHeight
          (fun j : Option (Fin d) => j.elim 1 (rationalShift f P.kernel P.rational z (u n)))) ∧
        ∀ i, Sublinear u (fun n => logHeight₁ (f.shift P.π c z (u n) i)) := by
  obtain ⟨d,l,hk,hl,⟨P⟩⟩ := frame_coordinates f c
  exact ⟨d,l,hk,hl,P,hg _ _ P.onto P.rational P.kernel,fun z _ hu he =>
    ⟨small f P.kernel P.rational z hu he,shift_field f P.kernel P.rational z hu he⟩⟩

end RPH.Small
