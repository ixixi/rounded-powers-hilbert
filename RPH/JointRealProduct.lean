module

public import RPH.JointReal
public import RPH.JointPoint

@[expose] public section


/-! A common cutoff for real roots in the full finite product. -/
noncomputable section
open Polynomial RPH.Groups Filter Topology
namespace RPH.Joint

variable {x ε : ℝ} {I : Type} [Fintype I]

theorem perturbed_real_product (hx : 1 < x) (hε : ε < Real.log x)
    (d : I → ℕ) (c : Coeff) (hc : ∀ i, DistinctRealRoots (c (d i))) :
    ∀ᶠ m : ℕ in atTop, ∀ (v : Coeff) (u : I → ℤ),
      (∀ i a, |(v (d i) a:ℝ) - (c (d i) a:ℝ)*(x^m)^(a.val+1)| ≤ Real.exp (ε*m)) →
      (∀ i, |(u i:ℝ)| ≤ Real.exp (ε*m)) →
      (∏ i, rationalFamily (offset (v (d i)) (u i))).Separable →
      ((∏ i, rationalFamily (offset (v (d i)) (u i))).map (algebraMap ℚ ℝ)).Splits ∧
        ∃ r : (Σ i, Fin (d i)) → ℝ, Function.Injective r ∧
          ∀ i a, aeval (r ⟨i,a⟩) (rationalFamily (offset (v (d i)) (u i))) = 0 := by
  filter_upwards [eventually_all.mpr fun i => perturbed_real hx hε _ (hc i)] with m hm
  intro v u hv hu
  exact real_product d _ fun i => hm i _ _ (hv i) (hu i)

theorem real_error_budget (hx : 1 < x) (d : I → ℕ) (c : Coeff)
    (hc : ∀ i, DistinctRealRoots (c (d i))) :
    ∃ ε : ℝ, 0 < ε ∧ ε < Real.log x ∧ ∀ᶠ m : ℕ in atTop, ∀ (v : Coeff) (u : I → ℤ),
      (∀ i a, |(v (d i) a:ℝ) - (c (d i) a:ℝ)*(x^m)^(a.val+1)| ≤ Real.exp (ε*m)) →
      (∀ i, |(u i:ℝ)| ≤ Real.exp (ε*m)) →
      ∀ i, DistinctRealRoots (offset (v (d i)) (u i)) := by
  obtain ⟨ε,he,hε⟩ := exists_between (Real.log_pos hx)
  refine ⟨ε,he,hε,?_⟩
  filter_upwards [eventually_all.mpr fun i => perturbed_real hx hε _ (hc i)] with m hm
  exact fun _ _ hv hu i => hm i _ _ (hv i) (hu i)

theorem splitCoeff_rounded_product (hx : 1 < x) (d : I → ℕ) :
    ∀ᶠ m : ℕ in atTop,
      (∏ i, rationalFamily (rounded x (splitCoeff (d i)) m)).Separable →
      ((∏ i, rationalFamily (rounded x (splitCoeff (d i)) m)).map (algebraMap ℚ ℝ)).Splits ∧
        ∃ r : (Σ i, Fin (d i)) → ℝ, Function.Injective r ∧
          ∀ i a, aeval (r ⟨i,a⟩) (rationalFamily (rounded x (splitCoeff (d i)) m)) = 0 := by
  filter_upwards [eventually_all.mpr fun i => splitCoeff_rounded_real hx (d i)] with m hm
  exact real_product d _ hm

end RPH.Joint
