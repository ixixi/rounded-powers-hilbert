module

public import RPH.LocalPermutationFamily
public import RPH.Meridian

@[expose] public section


/-! The complete set of lifts of a sufficiently small positive circle. -/
noncomputable section
open Polynomial Equiv Topology Filter RPH.RationalCover
open RPH.Meridian (Radius)
open scoped Classical unitInterval
namespace RPH.LocalPermutation

variable {p q : ℂ[X]} {V : Finset ℂ} {v : ↥V} {d : ℕ}
    {J : Type} {x : J → ℂ} {m : Perm J}

def half (R : Radius v) : C(I,ℂ) where
  toFun t := (Real.sqrt R.r : ℂ) * Complex.exp ((t : ℝ) * (Real.pi * Complex.I))
  continuous_toFun := by fun_prop

theorem half_zero (R : Radius v) : half R 0 = (Real.sqrt R.r : ℂ) := by simp [half]

theorem half_one (R : Radius v) : half R 1 = -half R 0 := by
  simp [half,Complex.exp_pi_mul_I]

theorem half_norm (R : Radius v) (t : I) : ‖half R t‖ = Real.sqrt R.r := by
  simp [half,Complex.norm_exp,Real.sqrt_nonneg]

theorem half_sq (R : Radius v) (t : I) :
    v.val + (half R t)^2 = (R.circle t).val := by
  rw [R.circle_apply]
  change v.val + ((Real.sqrt R.r : ℂ) * Complex.exp _)^2 = _
  rw [mul_pow, ← Complex.ofReal_pow,Real.sq_sqrt R.pos.le,sq,← Complex.exp_add]
  congr 3
  ring

structure Track (p q : ℂ[X]) (R : Radius v) {J : Type} (m : Perm J) where
  e : J ≃ Fiber p q V R.start
  path : J → C(I, Total p q V)
  base : ∀ j t, projection p q V (path j t) = R.circle t
  start : ∀ j, path j 0 = (e j).val
  finish : ∀ j, path j 1 = (e (m j)).val

theorem Family.small [Finite J] (S : Family p q v.val x m) (U : ℂ → Set ℂ)
    (hU : ∀ z, U z ∈ 𝓝 z) :
    ∀ᶠ z in 𝓝 (0 : ℂ), (z ≠ 0 → Function.Injective (fun i => S.s i z)) ∧
      ∀ i, ContinuousAt (S.s i) z ∧ q.eval (S.s i z) ≠ 0 ∧
        p.eval (S.s i z) / q.eval (S.s i z) = v.val + z ^ 2 ∧ S.s i z ∈ U (x i) := by
  have hd : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ i j, i ≠ j → z ≠ 0 → S.s i z ≠ S.s j z := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases he : i = j
    · exact Eventually.of_forall fun _ h => (h he).elim
    · exact (S.apart i j he).mono fun _ h _ => h
  have hu : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ i, S.s i z ∈ U (x i) := by
    apply eventually_all.mpr
    intro i
    exact (S.regular i).self_of_nhds.1.preimage_mem_nhds (by rw [S.center]; exact hU _)
  filter_upwards [hd,hu,eventually_all.mpr S.regular] with z hd' hu' he'
  exact ⟨fun hn i j hij => Classical.byContradiction fun h => hd' i j h hn hij,
    fun i => ⟨(he' i).1,(he' i).2.1,(he' i).2.2,hu' i⟩⟩

theorem Family.tracks [Finite J] (S : Family p q v.val x m) (h : Regular p q V d)
    (hc : Nat.card J = d) (U : ℂ → Set ℂ) (hU : ∀ z, U z ∈ 𝓝 z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ R : Radius v, R.r < δ →
      ∃ T : Track p q R m, ∀ i t, (T.path i t).val ∈ U (x i) := by
  obtain ⟨ε,hε,hsmall⟩ := Metric.eventually_nhds_iff.mp (S.small U hU)
  refine ⟨ε^2,pow_pos hε _,?_⟩
  intro R hr
  have he (t : I) : dist (half R t) 0 < ε := by
    rw [dist_zero_right,half_norm]
    exact (Real.sqrt_lt R.pos.le hε.le).mpr hr
  have hv (t : I) (i : J) := (hsmall (he t)).2 i
  have hb (i : J) (t : I) : p.eval (S.s i (half R t)) / q.eval (S.s i (half R t)) =
      (R.circle t).val := (hv t i).2.2.1.trans (half_sq R t)
  let path (i : J) : C(I, Total p q V) :=
    ⟨fun t => (mkFiber (R.circle t) (S.s i (half R t)) (hv t i).2.1 (hb i t)).val,
      (show Continuous (fun t => S.s i (half R t)) from continuous_iff_continuousAt.mpr
        fun t => ((hv t i).1.comp (half R).continuous.continuousAt)).subtype_mk _⟩
  have hp (i : J) (t : I) : projection p q V (path i t) = R.circle t := Subtype.ext (hb i t)
  let e : J → Fiber p q V R.start := fun i => ⟨path i 0,(hp i 0).trans R.circle.source⟩
  have hn : half R 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [half_norm]; exact (Real.sqrt_pos.mpr R.pos).ne')
  have hi : Function.Injective e := fun i j hij =>
    (hsmall (he 0)).1 hn (congrArg (fun z => z.val.val) hij)
  let _ : Finite (Fiber p q V R.start) := h.finite _
  let f := Equiv.ofBijective e ((Nat.bijective_iff_injective_and_card e).mpr
    ⟨hi,hc.trans (h.card _).symm⟩)
  refine ⟨⟨f,path,hp,fun _ => rfl,?_⟩,fun i t => (hv t i).2.2.2⟩
  intro i
  apply Subtype.ext
  change S.s i (half R 1) = S.s (m i) (half R 0)
  rw [half_one,S.turn]

end RPH.LocalPermutation
