module

public import RPH.CoefficientBounds

@[expose] public section


/-! The certificate is homogeneous even at the fixed bidegree used in its Sylvester determinant. -/
noncomputable section
open Polynomial
open scoped Classical
namespace RPH.Bounds
variable {k D : ℕ} {K : Type} [Field K]

theorem degree_C (p : Params k K) : totalDegree (C p) = p.totalDegree := by
  by_cases h : p = 0
  · simp [h,totalDegree]
  simp [totalDegree,support_C h]

theorem scalar (F : Family k K) (c : K) :
    c • F = C (MvPolynomial.C c) * F := by
  ext n
  rw [coeff_C_mul, coeff_smul, MvPolynomial.smul_eq_C_mul]

theorem cert_scale (F : Family k K) {c : K} (hc : c ≠ 0) :
    certificate (c • F) = c ^ ((F.natDegree - 1) + F.natDegree + 1) • certificate F := by
  have hs : IsSMulRegular (Params k K) c := smul_right_injective _ hc
  rw [certificate,certificate,leadingCoeff_smul_of_smul_regular _ hs,
    natDegree_smul_of_smul_regular _ hs,scalar,derivative_C_mul,
    resultant_C_mul_left,resultant_C_mul_right,
    MvPolynomial.smul_eq_C_mul,MvPolynomial.smul_eq_C_mul,map_pow,pow_succ,pow_add]
  ring

def cert (k D d : ℕ) : Template k (Index k) :=
  let p := input k D
  C (p.coeff d * resultant p p.derivative d (d-1))

theorem normalized_nat {F : Family k K} (hf : F ≠ 0) :
    (normalized F).natDegree = F.natDegree :=
  natDegree_smul_of_smul_regular _ (smul_right_injective _ (inv_ne_zero (pivot_ne hf)))

theorem cert_at {F : Family k K} (hf : F ≠ 0) (hD : totalDegree F ≤ D) :
    applyAt (cert k D F.natDegree) (coordinates (normalized F)) =
      C (certificate (normalized F)) := by
  have h := apply_input (normalized F) ((normalized_degree hf).trans_le hD)
  unfold applyAt at h
  dsimp only [applyAt,cert]
  rw [map_C,_root_.map_mul,← resultant_map_map,← derivative_map,← coeff_map,h,
    certificate,leadingCoeff,normalized_nat hf]

theorem resultant_bounds (k B D : ℕ) : ResultantBounds k B D := by
  obtain ⟨D',hd,C',hc,h⟩ := uniform (fun d : Fin (D+1) => cert k D d.val)
  refine ⟨D',hd,C',hc,?_⟩
  intro K fld num F hF
  have hf : F ≠ 0 := by
    intro h
    exact (Nat.ne_of_gt hF.2.1) (by rw [h,natDegree_zero])
  let d : Fin (D+1) := ⟨F.natDegree, Nat.lt_succ_of_le
    (hF.2.2.1.trans hF.2.2.2.1)⟩
  have hp := inv_ne_zero (pivot_ne hf)
  have ht := h K F hf d
  dsimp only [d] at ht
  rw [cert_at hf hF.2.2.2.1,degree_C,normalized,cert_scale _ hp,← smul_C,
    polyHeight_scaling _ (pow_ne_zero _ hp)] at ht
  simpa only [MvPolynomial.totalDegree,MvPolynomial.support_smul_eq (pow_ne_zero _ hp)] using ht

theorem regular {a : Fin k → ℝ} (hn : MovingNonzero a) : RegularSpecializations a :=
  regular_of_nonzero hn fun B D _ _ => resultant_bounds k B D

end RPH.Bounds
