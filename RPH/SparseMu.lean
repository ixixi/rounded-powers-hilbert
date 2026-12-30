module

public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section


/-! The common value of the polynomial coordinates on a product fibre. -/
noncomputable section
namespace RPH.Sparse
open Polynomial Finset

/-- A transcendental element has a pole at some valuation trivial on
the base field. Take a valuation ring containing the integral closure
and missing the element. -/
theorem pole_over {K : Type} [Field K] [Algebra ℂ K] (D : IntermediateField ℂ K)
    {μ : K} (hμ : ¬ IsAlgebraic D μ) :
    ∃ V : ValuationSubring K, (∀ a : D, algebraMap D K a ∈ V) ∧ μ ∉ V := by
  have hx : μ ∉ (integralClosure D K).toSubring :=
    fun h => hμ (IsIntegral.isAlgebraic (R := D) (x := μ) h)
  obtain ⟨V,hV,h⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hx
  exact ⟨V,fun a => hV ((integralClosure D K).algebraMap_mem a),h⟩

/-- For any fixed product in the base field, the equations
`pᵢ(Yᵢ) = μ` force μ to be algebraic. Only nonnegative powers occur. -/
theorem product_mu_constant {K : Type} [Field K] [Algebra ℂ K] (D : IntermediateField ℂ K)
    {n : ℕ} (hn : 0 < n) (Y : Fin n → K) (ρ : D)
    (hy : ∏ i, Y i = algebraMap D K ρ) (μ : K) (p : Fin n → Polynomial D)
    (he : ∀ i, Polynomial.aeval (Y i) (p i) = μ) : IsAlgebraic D μ := by
  by_contra hμ
  obtain ⟨V,hD,hV⟩ := pole_over D hμ
  have hout (i : Fin n) : Y i ∉ V := by
    intro hi
    apply hV
    rw [← he i,aeval_eq_sum_range]
    apply V.toSubring.sum_mem
    intro j _
    rw [Algebra.smul_def]
    exact V.toSubring.mul_mem (hD _) (V.toSubring.pow_mem hi _)
  have hin (i : Fin n) : (Y i)⁻¹ ∈ V := (V.mem_or_inv_mem _).resolve_left (hout i)
  have hne (i : Fin n) : Y i ≠ 0 := fun h => hout i (h.symm ▸ V.zero_mem)
  let i : Fin n := ⟨0,hn⟩
  let T := univ.erase i
  have heq : Y i = algebraMap D K ρ * ∏ j ∈ T, (Y j)⁻¹ := by
    have hp : Y i * ∏ j ∈ T, Y j = algebraMap D K ρ :=
      (univ.mul_prod_erase Y (mem_univ i)).trans hy
    rw [prod_inv_distrib,← hp,mul_assoc,mul_inv_cancel₀ (prod_ne_zero_iff.mpr
      (fun j _ => hne j)),mul_one]
  apply hout i
  rw [heq]
  exact V.toSubring.mul_mem (hD ρ) (V.toSubring.prod_mem (fun j _ => hin j))

theorem product_mu_algebraic {K : Type} [Field K] [Algebra ℂ K] (D : IntermediateField ℂ K)
    {n : ℕ} (hn : 0 < n) (Y : Fin n → K) (hy : ∏ i, Y i = 1)
    (μ : K) (p : Fin n → Polynomial D)
    (he : ∀ i, Polynomial.aeval (Y i) (p i) = μ) : IsAlgebraic D μ :=
  product_mu_constant D hn Y 1 (by rwa [map_one]) μ p he

end RPH.Sparse
