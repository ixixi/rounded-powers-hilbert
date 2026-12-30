module

public import RPH.SmallBasis

@[expose] public section


/-! Scalar estimates for rational outputs of integral polynomial expressions
in conjugate coefficients. A single complex embedding suffices because a
common denominator gives an ordinary integer. -/
noncomputable section
open NumberField Height
open scoped Classical
namespace RPH.Trace
variable {K : Type} [Field K] [NumberField K] {u v : ℝ} {x y : ℂ}

def Controlled (x : ℂ) (u : ℝ) : Prop :=
  ‖x‖ ≤ Real.exp u ∧ ∃ n : ℕ, n ≠ 0 ∧ (n : ℝ) ≤ Real.exp u ∧ IsIntegral ℤ ((n : ℂ) * x)

theorem Controlled.mul (hx : Controlled x u) (hy : Controlled y v) :
    Controlled (x*y) (u+v) := by
  obtain ⟨h,n,hn,hn',ha⟩ := hx
  obtain ⟨h',m,hm,hm',hb⟩ := hy
  rw [Controlled,Real.exp_add,norm_mul]
  refine ⟨mul_le_mul h h' (by positivity) (by positivity),n*m,mul_ne_zero hn hm,?_,?_⟩
  · rw [Nat.cast_mul]
    exact mul_le_mul hn' hm' (by positivity) (by positivity)
  rw [Nat.cast_mul,mul_mul_mul_comm]
  exact ha.mul hb

theorem Controlled.add (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : Controlled x u) (hy : Controlled y v) : Controlled (x+y) (u+v+Real.log 2) := by
  obtain ⟨h,n,hn,hn',ha⟩ := hx
  obtain ⟨h',m,hm,hm',hb⟩ := hy
  rw [Controlled,Real.exp_add,Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  refine ⟨(norm_add_le _ _).trans ?_,n*m,mul_ne_zero hn hm,?_,?_⟩
  · rw [mul_two]
    exact add_le_add (h.trans (Real.exp_le_exp.mpr (by linarith)))
      (h'.trans (Real.exp_le_exp.mpr (by linarith)))
  · rw [Nat.cast_mul,Real.exp_add]
    exact (mul_le_mul hn' hm' (by positivity) (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) (by norm_num))
  rw [Nat.cast_mul,mul_add,mul_comm (n : ℂ),mul_assoc,mul_comm (m : ℂ) n,
    mul_assoc]
  exact ((isIntegral_natCast (R := ℤ) m).mul ha).add ((isIntegral_natCast (R := ℤ) n).mul hb)

theorem Controlled.mono (hx : Controlled x u) (h : u ≤ v) : Controlled x v := by
  obtain ⟨h',n,hn,hn',ha⟩ := hx
  exact ⟨h'.trans (Real.exp_le_exp.mpr h),n,hn,hn'.trans (Real.exp_le_exp.mpr h),ha⟩

theorem embedding_bound (σ : K →ₐ[ℚ] ℂ) (a : K) :
    ‖σ a‖ ≤ Real.exp (logHeight₁ a) := by
  let w := InfinitePlace.mk σ.toRingHom
  have hn : Real.posLog (w a) ≤ logHeight₁ a := by
    rw [NumberField.logHeight₁_eq]
    refine le_add_of_le_of_nonneg ?_ (finsum_nonneg fun _ => Real.posLog_nonneg)
    refine le_trans ?_ (Finset.single_le_sum (f := fun v : InfinitePlace K =>
      (v.mult : ℝ) * Real.posLog (v a))
      (fun i _ => mul_nonneg (by positivity) Real.posLog_nonneg) (Finset.mem_univ w))
    exact le_mul_of_one_le_left Real.posLog_nonneg
      (Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr w.mult_ne_zero))
  have hx : Real.log (max 1 ‖σ a‖) ≤ logHeight₁ a := by
    rw [← Real.posLog_eq_log_max_one (norm_nonneg (σ a))]
    exact hn
  exact (le_max_right _ _).trans ((Real.log_le_iff_le_exp (by positivity)).mp hx)

theorem embedded (σ : K →ₐ[ℚ] ℂ) (a : K) : Controlled (σ a) (logHeight₁ a) := by
  obtain ⟨n,hn,hb,hi⟩ := NumberField.exists_nat_le_mulHeight₁ a
  refine ⟨embedding_bound σ a,n,hn,?_,?_⟩
  · rw [logHeight₁_eq_log_mulHeight₁,Real.exp_log (by positivity)]
    exact hb
  simpa only [map_mul,map_natCast] using hi.map σ

theorem rational_height {q : ℚ} (h : Controlled (q : ℂ) u) (hu : 0 ≤ u) :
    logHeight₁ q ≤ 3 * u := by
  obtain ⟨hq,n,hn,hn',hnq⟩ := h
  have hi : IsIntegral ℤ ((n : ℚ) * q) := by
    rw [← isIntegral_ratCast_iff (K := ℂ),Rat.cast_mul,Rat.cast_natCast]
    exact hnq
  let a : 𝓞 ℚ := ⟨_,hi⟩
  let b : 𝓞 ℚ := ⟨n,isIntegral_natCast (R := ℤ) n⟩
  have h₁ : logHeight₁ ((n : ℚ) * q) ≤ 2 * u := by
    have hh := Conjugate.integer_height a
      (Real.one_le_exp (x := 2*u) (by positivity)) (fun v => by
        change v ((n : ℚ) * q) ≤ _
        rw [map_mul,InfinitePlace.map_natCast,show v q = ‖q‖ from v.map_ratCast q,
          two_mul,Real.exp_add]
        rw [Complex.norm_ratCast] at hq
        exact mul_le_mul hn' hq (by positivity) (by positivity))
    simp only [Module.finrank_self,Nat.cast_one,one_mul,Real.log_exp] at hh
    exact hh
  have h₂ : logHeight₁ (n : ℚ) ≤ u := by
    have hh := Conjugate.integer_height b (Real.one_le_exp hu) fun v => by
      change v (n : ℚ) ≤ _
      rw [InfinitePlace.map_natCast]
      exact hn'
    simp only [Module.finrank_self,Nat.cast_one,one_mul,Real.log_exp] at hh
    exact hh
  have ht := logHeight₁_mul_le ((n : ℚ) * q) ((n : ℚ)⁻¹)
  rw [mul_right_comm, mul_inv_cancel₀ (by exact_mod_cast hn),one_mul,logHeight₁_inv] at ht
  linarith

end RPH.Trace
