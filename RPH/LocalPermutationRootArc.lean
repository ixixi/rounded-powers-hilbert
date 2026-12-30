module

public import RPH.LocalPermutationApply

@[expose] public section


/-! The single distinguished block of a free pencil. A positive turn of
the parameter multiplies its Nth roots by exp(2 π i / N). -/
noncomputable section
open Polynomial Equiv Topology Filter RPH.RationalCover
open RPH.Meridian (Radius Based)
open scoped Classical unitInterval
namespace RPH.LocalPermutation

variable {V : Finset ℂ} {v : ↥V} {N : ℕ} {f : ℂ[X]}

def rootTurn (N : ℕ) : C(I,ℂ) where
  toFun t := Complex.exp ((t : ℝ) * (2 * Real.pi * Complex.I) / N)
  continuous_toFun := by fun_prop

theorem rootTurn_zero (N : ℕ) : rootTurn N 0 = 1 := by simp [rootTurn]

theorem rootTurn_one (N : ℕ) :
    rootTurn N 1 = Complex.exp (2 * Real.pi * Complex.I / N) := by simp [rootTurn]

theorem rootTurn_pow (hN : 0 < N) (R : Radius v) (t : I) :
    (R.r : ℂ) * rootTurn N t ^ N = (R.circle t).val - v.val := by
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  change _ * Complex.exp _ ^ N = _
  rw [R.circle_apply,add_sub_cancel_left,← Complex.exp_nat_mul,mul_div_cancel₀ _ hn]

theorem zero_factor (hf : f.derivative.eval 0 ≠ 0) :
    ∃ P : ℂ[X], f - C (f.eval 0) = X * P ∧ P.eval 0 ≠ 0 := by
  have he : (f - C (f.eval 0)).IsRoot 0 := by simp [IsRoot.def]
  obtain ⟨P,hP⟩ := dvd_iff_isRoot.mpr he
  rw [map_zero,sub_zero] at hP
  refine ⟨P,hP,?_⟩
  have h := congrArg (fun Q : ℂ[X] => Q.derivative.eval 0) hP
  simp only [map_sub,derivative_C,sub_zero,derivative_mul,derivative_X,one_mul,
    eval_add,eval_mul,eval_X,zero_mul,add_zero] at h
  exact h ▸ hf

theorem root_chart (hN : 0 < N) {c : ℂ} (hc : c ≠ 0) :
    ∃ u : ℂ → ℂ, ∀ᶠ z in 𝓝 c, ContinuousAt u z ∧ u z ≠ 0 ∧ (u z)^N = z := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq c hN
  have hn : a ≠ 0 := by rintro rfl; exact hc (ha.symm.trans (zero_pow hN.ne'))
  have hd : ((X:ℂ[X])^N - C c * 1).derivative.eval a ≠ 0 := by
    rw [mul_one,map_sub,derivative_C,sub_zero,derivative_X_pow,eval_mul,
      eval_C,eval_pow,eval_X]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hN.ne') (pow_ne_zero _ hn)
  obtain ⟨A⟩ := simple_chart (by simp : (1:ℂ[X]).eval a ≠ 0)
    (by simp [ha]) hd
  have ht : Tendsto (fun z : ℂ => z - c) (𝓝 c) (𝓝 0) := by
    simpa using! (continuousAt_id (x := c)).sub_const c
  refine ⟨fun z => A.inv (z - c),?_⟩
  filter_upwards [ht.eventually A.valid, eventually_ne_nhds hc] with z hz hzne
  have hs : (A.inv (z - c))^N = z := by
    simpa using hz.2.2
  refine ⟨(A.inv.continuousAt hz.1).comp (f := fun z => z-c) (by fun_prop),?_,hs⟩
  intro h
  exact hzne (hs.symm.trans (by rw [h,zero_pow hN.ne']))

theorem zero_unit (hf : f.derivative.eval 0 ≠ 0) (hN : 0 < N) :
    ∃ u : ℂ → ℂ, ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt u z ∧ u z ≠ 0 ∧
      f.eval (z / (u z)^N) = f.eval 0 + z := by
  obtain ⟨P,hP,hp⟩ := zero_factor hf
  obtain ⟨u,hu⟩ := root_chart hN hp
  obtain ⟨A⟩ := simple_chart (by simp : (1:ℂ[X]).eval 0 ≠ 0)
    (by simp : (f - C (f.eval 0) * 1).eval 0 = 0) (by simpa using hf)
  refine ⟨fun z => u (P.eval (A.inv z)),?_⟩
  have ht : Tendsto (fun z => P.eval (A.inv z)) (𝓝 0) (𝓝 (P.eval 0)) := by
    have hs := (P.continuous.continuousAt.comp (A.inv.continuousAt A.zero)).tendsto
    simpa only [Function.comp_apply,A.at_zero] using! hs
  filter_upwards [ht.eventually hu,A.valid] with z hz hv
  refine ⟨hz.1.comp (f := fun z => P.eval (A.inv z)) (P.continuous.continuousAt.comp (A.inv.continuousAt hv.1)),hz.2.1,?_⟩
  have he : f.eval (A.inv z) = f.eval 0 + z := by simpa using hv.2.2
  have ha := congrArg (eval (A.inv z)) hP
  rw [eval_sub,eval_C,eval_mul,eval_X,he,add_sub_cancel_left] at ha
  have hn : P.eval (A.inv z) ≠ 0 := hz.2.2 ▸ pow_ne_zero N hz.2.1
  rw [hz.2.2,← show A.inv z = z / P.eval (A.inv z) from (eq_div_iff hn).mpr ha.symm,he]

theorem zero_arc (hf : f.derivative.eval 0 ≠ 0) (hv : v.val = f.eval 0) (hN : 0 < N) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ R : Radius v, R.r < δ → ∃ A : C(I,ℂ),
      (∀ t, f.eval (A t ^ N) = (R.circle t).val) ∧ A 1 = rootTurn N 1 * A 0 := by
  obtain ⟨u,hu⟩ := zero_unit hf hN
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp hu
  refine ⟨δ,hδ,?_⟩
  intro R hr
  let w : C(I,ℂ) := ⟨fun t => (R.circle t).val - v.val,(continuous_subtype_val.comp R.circle.continuous).sub continuous_const⟩
  have hw (t : I) : dist (w t) 0 < δ := by
    rw [dist_zero_right]
    change ‖(R.circle t).val - v.val‖ < δ
    rw [← dist_eq_norm,show dist (R.circle t).val v.val = R.r from R.dist_project (Splitting.turn 1 t)]
    exact hr
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (R.r : ℂ) hN
  let A : C(I,ℂ) := ⟨fun t => a * rootTurn N t / u (w t),
    (continuous_const.mul (rootTurn N).continuous).div
      (continuous_iff_continuousAt.mpr fun t => (hh (hw t)).1.comp w.continuous.continuousAt)
      (fun t => (hh (hw t)).2.1)⟩
  refine ⟨A,?_,?_⟩
  · intro t
    change f.eval ((a * rootTurn N t / u (w t)) ^ N) = _
    rw [div_pow,mul_pow,ha,rootTurn_pow hN]
    change f.eval (w t / u (w t)^N) = _
    rw [(hh (hw t)).2.2,← hv]
    exact add_sub_cancel _ _
  · have he : w 1 = w 0 := by simp [w]
    change a * rootTurn N 1 / u (w 1) = _ * (a * rootTurn N 0 / u (w 0))
    rw [he,rootTurn_zero]
    ring

end RPH.LocalPermutation
