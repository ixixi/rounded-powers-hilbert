module

public import RPH.Basic

@[expose] public section


/-! Normalize by one nonzero coefficient of the leading term, before
multiplying any root by a leading coefficient. -/
noncomputable section
open Polynomial
open scoped Classical
namespace RPH
variable {k : ℕ} {K : Type} [Field K]

def pivotPosition (s : Finset (Fin k →₀ ℕ)) : Fin k →₀ ℕ :=
  if h : s.Nonempty then h.choose else 0

def pivot (F : Family k K) : K :=
  F.leadingCoeff.coeff (pivotPosition F.leadingCoeff.support)

def normalized (F : Family k K) : Family k K := (pivot F)⁻¹ • F

theorem pivot_ne {F : Family k K} (h : F ≠ 0) : pivot F ≠ 0 := by
  have hs : F.leadingCoeff.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (by simpa)
  rw [pivot, ← MvPolynomial.mem_support_iff, pivotPosition, dite_eq_left hs]
  exact hs.choose_spec

theorem pivot_scaling (F : Family k K) {c : K} (hc : c ≠ 0) :
    pivot (c • F) = c * pivot F := by
  have hs : IsSMulRegular (Params k K) c := by
    exact smul_right_injective _ hc
  simp only [pivot,leadingCoeff_smul_of_smul_regular _ hs,
    MvPolynomial.support_smul_eq hc,MvPolynomial.coeff_smul,smul_eq_mul]

theorem normalized_scaling (F : Family k K) {c : K} (hc : c ≠ 0) :
    normalized (c • F) = normalized F := by
  rw [normalized,normalized,pivot_scaling _ hc, smul_smul,mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ hc,mul_one]

theorem normalized_pivot {F : Family k K} (h : F ≠ 0) : pivot (normalized F) = 1 := by
  rw [normalized,pivot_scaling _ (inv_ne_zero (pivot_ne h)),inv_mul_cancel₀ (pivot_ne h)]

theorem coeffIndex_scaling (F : Family k K) {c : K} (hc : c ≠ 0) :
    coeffIndex (c • F) = coeffIndex F := by
  ext i
  simp [coeffIndex,Finset.mem_sigma,Polynomial.mem_support_iff,Polynomial.coeff_smul,
    MvPolynomial.mem_support_iff,hc]

theorem polyHeight_scaling [NumberField K] (F : Family k K) {c : K} (hc : c ≠ 0) :
    polyHeight (c • F) = polyHeight F := by
  let e : ↥(coeffIndex F) ≃ ↥(coeffIndex (c • F)) :=
    Equiv.subtypeEquiv (Equiv.refl _) (by simp [coeffIndex_scaling F hc])
  have h : coeffTuple (c • F) ∘ e = c • coeffTuple F := by
    funext i
    change ((c • F).coeff i.val.1).coeff i.val.2 = c * (F.coeff i.val.1).coeff i.val.2
    rw [coeff_smul,MvPolynomial.coeff_smul,smul_eq_mul]
  unfold polyHeight
  rw [← Height.logHeight_comp_equiv e, h, Height.logHeight_smul_eq_logHeight _ hc]

theorem polyHeight_normalized [NumberField K] {F : Family k K} (h : F ≠ 0) :
    polyHeight (normalized F) = polyHeight F :=
  polyHeight_scaling F (inv_ne_zero (pivot_ne h))
end RPH
