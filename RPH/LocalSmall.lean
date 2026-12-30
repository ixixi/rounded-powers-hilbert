module

public import RPH.Small
public import RPH.LocalProjection

@[expose] public section


/-! A uniform bound on shift heights, stable under arbitrary subsequences. -/
noncomputable section
open NumberField Height Filter
open scoped Classical Topology
namespace RPH.LocalSmall
open RPH.Projection (Split)
open RPH.LocalProjection
open RPH.Small (denominator rational_bound rescale tuple_height int_cast_height)
variable {k d l : ℕ} {K : Type} [Field K] [NumberField K]

variable {a : ℕ → Fin k → ℝ} (f : LocalFrame a K)
  {π : (Fin k → K) →ₗ[K] (Fin d → K)} {c : ℕ}

theorem rational_finite (hk : LinearMap.ker π = f.W c) (hp : Frame.RationalProjection π)
    {z : ℕ → Fin k → ℤ} (hz : BoundedRoundingAt a z) :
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
      ‖f.incl (f.shift π c z n i)‖ ≤ C * errorSizeAt a (f.M*n+c) (z (f.M*n+c)) := by
  let σ := AlgEquiv.refl (R := ℚ) (A₁ := K)
  let b (u : Fin f.s → ℤ) :=
    (π (f.coeff c (.inl σ) (f.value u)) - f.projected π c u) i
  let p (j : Fin k) := π (Pi.single j 1) i
  refine ⟨(∑ j, ‖f.incl (p j)‖) + ∑ u ∈ f.support, ‖f.incl (b u)‖,fun z n => ?_⟩
  let m := f.M*n+c
  let R := errorSizeAt a m (z m)
  have hr : 1 ≤ R := one_le_errorSizeAt _ _ _
  have e (j : Fin k) : ‖f.incl ((z m j : K) - σ.symm (f.center m j))‖ ≤ R := by
    change ‖f.incl ((z m j : K) - f.center m j)‖ ≤ R
    rw [map_sub,map_intCast,f.lift_center]
    have h : |(z m j : ℝ) - a m j| ≤ R := Finset.le_sup'
      (fun t : Option (Fin k) => t.elim 1 (fun i => |(z m i : ℝ) - a m i|))
      (Finset.mem_univ (some j))
    simpa using (show ‖(((z m j : ℝ) - a m j : ℝ) : ℂ)‖ ≤ R by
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
      B + logErrorAt a (f.M*n+c) (z (f.M*n+c)) := by
  have h : clearable (fun n => algebraMap ℚ K (rationalShift f hk hp z n i)) := by
    simp only [rationalShift_eq]
    exact f.shift_clearable π hk z i
  apply rational_bound (denominator h) (fun _ => one_le_errorSizeAt _ _ _)
  obtain ⟨C,hC⟩ := shift_norm f hk i
  refine ⟨C,fun n => ?_⟩
  have hb := hC z n
  rw [← rationalShift_eq f hk hp z n i,AlgHom.commutes] at hb
  simpa using hb

theorem shift_height (hk : LinearMap.ker π = f.W c) (hp : Frame.RationalProjection π)
    (z : ℕ → Fin k → ℤ) {u : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    (he : Sublinear (fun n => f.M*u n+c)
      (fun n => logErrorAt a (f.M*u n+c) (z (f.M*u n+c)))) (i : Fin d) :
    Sublinear u (fun n => logHeight₁ (rationalShift f hk hp z (u n) i)) := by
  obtain ⟨B,hB⟩ := shift_height_bound f hk hp z i
  have h : Sublinear u (fun _ => B) := (tendsto_const_nhds (x := B)).div_atTop
    (tendsto_natCast_atTop_atTop.comp hu)
  apply (h.add (rescale f.pos hu (fun _ => logErrorAt_nonneg _ _ _) he)).mono
  · intro n
    positivity
  · exact fun n => hB (u n)

theorem small (hk : LinearMap.ker π = f.W c) (hp : Frame.RationalProjection π)
    (z : ℕ → Fin k → ℤ) {u : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    (he : Sublinear (fun n => f.M*u n+c)
      (fun n => logErrorAt a (f.M*u n+c) (z (f.M*u n+c)))) :
    Sublinear u (fun n => logHeight
      (fun j : Option (Fin d) => j.elim 1 (rationalShift f hk hp z (u n)))) := by
  apply tuple_height
  rintro (_|i)
  · simp [Sublinear]
  · exact shift_height f hk hp z hu he i


theorem shift_field (hk : LinearMap.ker π = f.W c) (hp : Frame.RationalProjection π)
    (z : ℕ → Fin k → ℤ) {u : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    (he : Sublinear (fun n => f.M*u n+c)
      (fun n => logErrorAt a (f.M*u n+c) (z (f.M*u n+c)))) (i : Fin d) :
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
        Sublinear (fun n => f.M*u n+c) (fun n => logErrorAt a (f.M*u n+c) (z (f.M*u n+c))) →
        Sublinear u (fun n => logHeight
          (fun j : Option (Fin d) => j.elim 1 (rationalShift f P.kernel P.rational z (u n)))) ∧
        ∀ i, Sublinear u (fun n => logHeight₁ (f.shift P.π c z (u n) i)) := by
  obtain ⟨d,l,hk,hl,⟨P⟩⟩ := frame_coordinates f c
  exact ⟨d,l,hk,hl,P,hg _ _ P.onto P.rational P.kernel,fun z _ hu he =>
    ⟨small f P.kernel P.rational z hu he,shift_field f P.kernel P.rational z hu he⟩⟩

end RPH.LocalSmall
