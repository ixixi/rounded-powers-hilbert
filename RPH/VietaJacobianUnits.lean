module

public import RPH.VietaJacobian
public import Mathlib.FieldTheory.Separable

@[expose] public section


/-! The invertibility criterion uses units of all pairwise differences,
so it also applies to coefficient algebras with zero divisors. -/
noncomputable section
open Polynomial Finset
namespace RPH.VietaJacobian
variable {A : Type*} [CommRing A] {n : ℕ} {x : Fin n → A}

/-- Over an arbitrary commutative ring, separability of a split monic
polynomial is equivalent to invertibility of each root difference. -/
theorem separable_iff :
    (∏ i, (X - C (x i))).Separable ↔ ∀ i j, i ≠ j → IsUnit (x i - x j) := by
  constructor
  · intro hs i j hij
    rw [← insert_erase (mem_univ i),prod_insert (notMem_erase _ _),
      ← insert_erase (mem_erase_of_ne_of_mem hij.symm (mem_univ j)),
      prod_insert (notMem_erase _ _), ← mul_assoc] at hs
    obtain ⟨a,b,hab⟩ := hs.of_mul_left.isCoprime
    have h := congrArg (Polynomial.eval (x i)) hab
    simp only [eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,mul_zero,zero_add,eval_one] at h
    exact isUnit_iff_exists_inv'.mpr ⟨_,h⟩
  · intro h
    exact separable_prod (fun {i j} hij => isCoprime_X_sub_C_of_isUnit_sub (h i j hij))
      (fun _ => separable_X_sub_C)

theorem differences_iff :
    IsUnit (∏ i, ∏ j ∈ Ioi i, (x i - x j)) ↔ ∀ i j, i ≠ j → IsUnit (x i - x j) := by
  rw [IsUnit.prod_univ_iff]
  constructor
  · intro hu i j hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact IsUnit.prod_iff.mp (hu i) j (mem_Ioi.mpr h)
    · rw [← neg_sub (x j) (x i)]
      apply IsUnit.neg
      exact IsUnit.prod_iff.mp (hu j) i (mem_Ioi.mpr h)
  · exact fun h i => IsUnit.prod_iff.mpr fun j hj => h i j (mem_Ioi.mp hj).ne

variable (R : Type*) [CommRing R] [Algebra R A]

theorem jac_isUnit_iff :
    IsUnit (jac R x).det ↔ (∏ i, (X - C (x i))).Separable := by
  rw [det_jac_product, differences_iff, separable_iff]

theorem signed_isUnit_iff :
    IsUnit (signed R x).det ↔ (∏ i, (X - C (x i))).Separable := by
  rw [signed_eq,Matrix.det_neg,IsUnit.mul_iff,jac_isUnit_iff,separable_iff,separable_iff]
  simp only [Pi.neg_apply,neg_sub_neg]
  refine ⟨fun h i j hij => h.2 j i hij.symm,fun h => ⟨?_,fun i j hij => h j i hij.symm⟩⟩
  exact (isUnit_one.neg).pow _

theorem units_of_factorization {p : R[X]} (hs : p.Separable)
    (hx : p.map (algebraMap R A) = ∏ i, (X - C (x i))) :
    IsUnit (jac R x).det ∧ IsUnit (signed R x).det := by
  rw [jac_isUnit_iff, signed_isUnit_iff, ← hx]
  exact ⟨hs.map,hs.map⟩

theorem coefficients_of_factorization {p : R[X]}
    (hx : p.map (algebraMap R A) = ∏ i, (X - C (x i))) (i : Fin n) :
    MvPolynomial.aeval x (coeffPoly R n i) = algebraMap R A (p.coeff (n-(i.val+1))) := by
  rw [eval_coeffPoly, ← hx, coeff_map]

theorem jac_ne_zero_iff [IsDomain A] :
    (jac R x).det ≠ 0 ↔ Function.Injective x := by
  rw [det_jac, Matrix.det_vandermonde_ne_zero_iff]
  simp only [Function.Injective,Pi.neg_apply,neg_inj]

end RPH.VietaJacobian

namespace RPH.VietaJacobian
open MvPolynomial in
theorem labelled_isUnit {A ι : Type*} [CommRing A] [Fintype ι] {n : ℕ}
    (R : Type*) [CommRing R] [Algebra R A] {p : R[X]} {y : ι → A}
    (e : Fin n ≃ ι) (hs : p.Separable)
    (hy : p.map (algebraMap R A) = ∏ i, (Polynomial.X - Polynomial.C (y i))) :
    IsUnit (Matrix.of fun (i j : Fin n) =>
      aeval y (pderiv (e j) (esymm ι R (i.val+1)))).det := by
  have hx : p.map (algebraMap R A) = ∏ i, (Polynomial.X - Polynomial.C (y (e i))) :=
    hy.trans (Fintype.prod_equiv e _ _ (fun _ => rfl)).symm
  rw [det_labelled]
  have h := (units_of_factorization R (x := y ∘ e) hs hx).1
  rw [det_jac] at h
  exact h
end RPH.VietaJacobian
