module

public import RPH.Joint
public import RPH.JointRealProduct

@[expose] public section

/-! Real-root and coefficientwise floor specializations of the product theorem. -/
noncomputable section
open Polynomial RPH.Groups Filter
open scoped Classical
namespace RPH.Joint

variable {I : Type} [Fintype I] [Nonempty I] {k : ℕ} {x : ℝ}

theorem simultaneous_real (hx : 1 < x) (U : Uniform (consecutive x k))
    (d : I → ℕ) (hd : ∀ i, 2 ≤ d i ∧ d i ≤ k) (c : Coeff) (hc : ∀ i a, c (d i) a ≠ 0)
    (hr : ∀ i, DistinctRealRoots (c (d i))) :
    ∃ ε : ℝ, 0 < ε ∧ ε < Real.log x ∧ ∀ᶠ m : ℕ in atTop,
      ∀ (v : Coeff) (u : I → ℤ), Distinct d u →
      (∀ i a, |(v (d i) a:ℝ) - (c (d i) a:ℝ)*(x^m)^(a.val+1)| ≤ Real.exp (ε*m)) →
      (∀ i, |(u i:ℝ)| ≤ Real.exp (ε*m)) →
      Direct d (fun i => rationalFamily (offset (v (d i)) (u i))) ∧
      ((∏ i, rationalFamily (offset (v (d i)) (u i))).map (algebraMap ℚ ℝ)).Splits ∧
      ∃ r : (Σ i, Fin (d i)) → ℝ, Function.Injective r ∧
        ∀ i a, aeval (r ⟨i,a⟩) (rationalFamily (offset (v (d i)) (u i))) = 0 := by
  obtain ⟨δ,hδ,hN⟩ := simultaneous U d hd c hc
  obtain ⟨ε,he,hle⟩ := exists_between (lt_min hδ (Real.log_pos hx))
  obtain ⟨heδ,hex⟩ := lt_min_iff.mp hle
  refine ⟨ε,he,hex,?_⟩
  filter_upwards [hN,perturbed_real_product hx hex d c hr] with m hm hreal
  intro v u hu hv hb
  have hle' : Real.exp (ε*m) ≤ Real.exp (δ*m) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right heδ.le (by positivity))
  have h := hm v u hu (fun i a => (hv i a).trans hle') (fun i => (hb i).trans hle')
  exact ⟨h,hreal _ _ hv hb h.separable⟩

theorem rounded_direct (U : Uniform (consecutive x k))
    (d : I → ℕ) (hd : ∀ i, 2 ≤ d i ∧ d i ≤ k) (hi : Function.Injective d)
    (c : Coeff) (hc : ∀ i a, c (d i) a ≠ 0) :
    ∀ᶠ m : ℕ in atTop, Direct d (fun i => rationalFamily (rounded x (c (d i)) m)) := by
  obtain ⟨ε,he,hN⟩ := simultaneous U d hd c hc
  filter_upwards [hN] with m hm
  let v : Coeff := fun n => rounded x (c n) m
  have hu : Distinct d (fun _ => 0) := fun _ _ h e => (h (hi e)).elim
  have h1 : 1 ≤ Real.exp (ε*m) := Real.one_le_exp (by positivity)
  have hv (i : I) (a : Fin (d i)) :
      |(v (d i) a:ℝ) - (c (d i) a:ℝ)*(x^m)^(a.val+1)| ≤ Real.exp (ε*m) := by
    apply le_trans _ h1
    unfold v rounded
    rw [show (x^(a.val+1))^m = (x^m)^(a.val+1) by rw [← pow_mul,← pow_mul,mul_comm]]
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    exact le_of_lt (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _))
  have h := hm v _ hu hv (fun i => by simp [Real.exp_nonneg])
  have e (n) : offset (v n) 0 = v n := by funext a; simp [offset]
  simp only [e] at h
  exact h

/-- All degrees from two through k, with the signed elementary symmetric
coefficients of 1 through d and each coefficient floored separately. -/
theorem rounded_split (hx : 1 < x) (hk : 2 ≤ k) (U : Uniform (consecutive x k)) :
    ∀ᶠ m : ℕ in atTop,
      Direct (fun i : Set.Icc 2 k => i.val)
        (fun i => rationalFamily (rounded x (splitCoeff i.val) m)) ∧
      ((∏ i : Set.Icc 2 k, rationalFamily (rounded x (splitCoeff i.val) m)).map
        (algebraMap ℚ ℝ)).Splits ∧
      ∃ r : (Σ i : Set.Icc 2 k, Fin i.val) → ℝ, Function.Injective r ∧
        ∀ i a, aeval (r ⟨i,a⟩) (rationalFamily (rounded x (splitCoeff i.val) m)) = 0 := by
  let d := fun i : Set.Icc 2 k => i.val
  let : Nonempty (Set.Icc 2 k) := ⟨⟨2,le_rfl,hk⟩⟩
  filter_upwards [rounded_direct U d (fun i => i.property) Subtype.val_injective
    splitCoeff (fun i => splitCoeff_ne _),splitCoeff_rounded_product hx d] with m hm hr
  exact ⟨hm,hr hm.separable⟩

end RPH.Joint
