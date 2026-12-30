module

public import RPH.LocalPermutationRootArc

@[expose] public section


/-! The two reciprocal branch values really move sheets, including for N=1. -/
noncomputable section
open Polynomial Topology Filter RPH.RationalCover
open RPH.Meridian (Radius)
open scoped Classical unitInterval
namespace RPH.LocalPermutation

variable {V W : Finset ℂ} {v : ↥V} {N : ℕ} {f : ℂ[X]} {a : ℂ}

theorem pair_coord (ha : a = 1 ∨ a = -1) (hd : f.derivative.eval (2*a) ≠ 0) :
    ∃ A : OpenPartialHomeomorph ℂ ℂ, 0 ∈ A.source ∧ A 0 = a ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ A.source ∧
        f.eval (A z + (A z)⁻¹) = f.eval (2*a) + z ^ 2 := by
  have hn : a ≠ 0 := by rcases ha with rfl|rfl <;> norm_num
  have hv : a + a⁻¹ = 2*a := by rcases ha with rfl|rfl <;> norm_num
  have hx : a^2 = 1 := by rcases ha with rfl|rfl <;> norm_num
  obtain ⟨P,hP⟩ := dvd_iff_isRoot.mpr
    (by simp [IsRoot.def] : (f - C (f.eval (2*a))).IsRoot (2*a))
  have hp : P.eval (a + a⁻¹) ≠ 0 := by
    have hh := congrArg (fun Q : ℂ[X] => Q.derivative.eval (2*a)) hP
    simp [derivative_mul] at hh
    rw [hv,← hh]
    exact hd
  let g := fun z : ℂ => z + z⁻¹
  have hg : HasStrictDerivAt g (1 + -(a^2)⁻¹) a :=
    (hasStrictDerivAt_id a).add (hasStrictDerivAt_inv hn)
  have hc := ((P.hasStrictDerivAt (g a)).comp a hg).div (hasStrictDerivAt_id a) hn
  obtain ⟨u,d,hu,hun,hue⟩ := scaled_sqrt hc (div_ne_zero hp hn)
  have h1 : HasStrictDerivAt (fun x => x - a) 1 a := (hasStrictDerivAt_id a).sub_const a
  let w := fun z => (z-a) * u z
  have hw : HasStrictDerivAt w (1*u a + (a-a)*d) a := h1.mul hu
  have he := hw.hasStrictFDerivAt_equiv (by simpa using hun)
  let e := he.toOpenPartialHomeomorph _
  have hm : a ∈ e.source := he.mem_toOpenPartialHomeomorph_source
  have hz : e a = 0 := by change w a = 0; simp [w]
  have hz' : (0 : ℂ) ∈ e.target := hz ▸ e.map_source hm
  have ha' : e.symm 0 = a := by rw [← hz,e.left_inv hm]
  refine ⟨e.symm,hz',ha',?_⟩
  filter_upwards [e.open_target.mem_nhds hz',
    (e.continuousAt_symm hz').eventually_ne (by rwa [ha'] : e.symm 0 ≠ 0)] with z h hn'
  refine ⟨h,?_⟩
  let x := e.symm z
  have hx' : x ≠ 0 := hn'
  have hzx : (x-a) * u x = z := e.right_inv h
  have he' : g x - 2*a = (x-a)^2 / x := by
    change x + x⁻¹ - 2*a = _
    field_simp
    linear_combination -hx
  have H := congrArg (eval (g x)) hP
  rw [eval_sub,eval_C,eval_mul,eval_sub,eval_X,eval_C,he'] at H
  change f.eval (g x) = _
  have hu' : u x ^ 2 = P.eval (g x) / x := hue x
  rw [← hzx,mul_pow,hu',← sub_eq_iff_eq_add',H]
  ring

theorem pair_arc (hv : v.val = f.eval (2*a)) (ha : a = 1 ∨ a = -1)
    (hd : f.derivative.eval (2*a) ≠ 0) (hN : 0 < N) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ R : Radius v, R.r < δ → ∃ B : C(I,ℂ),
      (∀ t, B t ≠ 0 ∧ f.eval (B t ^ N + (B t ^ N)⁻¹) = (R.circle t).val) ∧
        (B 0)^N ≠ (B 1)^N := by
  obtain ⟨A,h0,ha',hh⟩ := pair_coord ha hd
  have hn : a ≠ 0 := by rcases ha with rfl|rfl <;> norm_num
  obtain ⟨u,hu⟩ := root_chart hN hn
  have ht : Tendsto A (𝓝 0) (𝓝 a) := ha' ▸ (A.continuousAt h0).tendsto
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp (hh.and (ht.eventually hu))
  refine ⟨ε^2,pow_pos hε _,?_⟩
  intro R hr
  have H (t : I) : dist (half R t) 0 < ε := by
    rw [dist_zero_right,half_norm]
    exact (Real.sqrt_lt R.pos.le hε.le).mpr hr
  let B : C(I,ℂ) := ⟨fun t => u (A (half R t)),continuous_iff_continuousAt.mpr
    fun t => (he (H t)).2.1.comp (f := fun t => A (half R t)) ((A.continuousAt (he (H t)).1.1).comp
      (half R).continuous.continuousAt)⟩
  have hb (t : I) : B t ^ N = A (half R t) := (he (H t)).2.2.2
  refine ⟨B,?_,?_⟩
  · intro t
    refine ⟨(he (H t)).2.2.1,?_⟩
    rw [hb,(he (H t)).1.2,← hv,half_sq]
  · rw [hb,hb]
    intro eq
    have heq := A.injOn (he (H 0)).1.1 (he (H 1)).1.1 eq
    rw [half_one] at heq
    have zero : half R 0 = 0 := by linear_combination heq / 2
    exact (Real.sqrt_pos.mpr R.pos).ne' ((half_norm R 0).symm.trans (by rw [zero,norm_zero]))

end RPH.LocalPermutation
