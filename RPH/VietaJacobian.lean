module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.Polynomial.Vieta

@[expose] public section


/-! The Jacobian of the elementary symmetric functions and of the signed
coefficients of the monic polynomial, in descending order after the leading
term. Both determinant identities are polynomial identities over any
commutative ring. -/
noncomputable section
open Finset MvPolynomial
namespace RPH.VietaJacobian

section Partial
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Type*) [CommRing R]

/-- Elementary symmetric function in the variables other than the given one. -/
def omitted (j : ι) (k : ℕ) : MvPolynomial ι R :=
  ∑ S ∈ (univ.erase j).powersetCard k, ∏ i ∈ S, X i

theorem omit_notMem {j : ι} {k : ℕ} {s : Finset ι}
    (h : s ∈ (univ.erase j).powersetCard k) : j ∉ s :=
  fun e => notMem_erase _ _ ((mem_powersetCard.mp h).1 e)

theorem split_esymm (j : ι) (k : ℕ) :
    esymm ι R (k+1) = omitted R j (k+1) + X j * omitted R j k := by
  have hdis : Disjoint ((univ.erase j).powersetCard (k+1))
      (((univ.erase j).powersetCard k).image (insert j)) := by
    rw [disjoint_left]
    intro S hS h
    obtain ⟨T,_,rfl⟩ := mem_image.mp h
    exact omit_notMem hS (mem_insert_self _ _)
  have hinj : Set.InjOn (insert j) (↑((univ.erase j).powersetCard k) : Set (Finset ι)) := by
    intro S hS T hT h
    exact (erase_insert (omit_notMem hS)).symm.trans
      ((congrArg (fun U : Finset ι => U.erase j) h).trans (erase_insert (omit_notMem hT)))
  unfold esymm
  rw [← insert_erase (mem_univ j), powersetCard_succ_insert (notMem_erase _ _),
    sum_union hdis, sum_image hinj, omitted, omitted, mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun S hS => prod_insert (omit_notMem hS))

theorem partial_omitted (j : ι) (k : ℕ) : pderiv j (omitted R j k) = 0 := by
  unfold omitted
  rw [map_sum]
  apply sum_eq_zero
  intro S hS
  have h := omit_notMem hS
  clear hS
  induction S using Finset.induction_on with
  | empty => rw [prod_empty,pderiv_one]
  | @insert i S hi ih =>
    rw [prod_insert hi,pderiv_mul,pderiv_X_of_ne (show i ≠ j from
      fun e => h (e ▸ mem_insert_self i S)),ih (fun e => h (mem_insert_of_mem e))]
    simp

theorem pderiv_esymm (j : ι) (k : ℕ) : pderiv j (esymm ι R (k+1)) = omitted R j k := by
  rw [split_esymm R j k, map_add, partial_omitted, pderiv_mul, pderiv_X_self, partial_omitted]
  simp

theorem partial_succ (j : ι) (k : ℕ) :
    pderiv j (esymm ι R (k+2)) =
      pderiv j (esymm ι R (k+1)) * (-X j) + esymm ι R (k+1) := by
  rw [pderiv_esymm,pderiv_esymm,split_esymm R j k]
  ring

theorem partial_zero (j : ι) : pderiv j (esymm ι R 1) = 1 := by
  rw [pderiv_esymm R j 0]
  simp [omitted]

end Partial

section Interpolation
variable {A : Type*} [CommRing A]
open Polynomial in
def rowPoly (e : ℕ → A) : ℕ → Polynomial A
  | 0 => 1
  | k+1 => rowPoly e k * Polynomial.X + Polynomial.C (e (k+1))

open Polynomial in
theorem rowPoly_degree [Nontrivial A] (e : ℕ → A) (k : ℕ) :
    (rowPoly e k).natDegree = k ∧ (rowPoly e k).Monic := by
  induction k with
  | zero => simp [rowPoly]
  | succ k ih =>
    rw [rowPoly]
    constructor
    · rw [natDegree_add_C,natDegree_mul_X ih.2.ne_zero,ih.1]
    · apply (ih.2.mul monic_X).add_of_left
      apply degree_lt_degree
      rw [natDegree_C,natDegree_mul_X ih.2.ne_zero]
      exact Nat.succ_pos _

variable (R : Type*) [CommRing R] [Algebra R A] {n : ℕ} (x : Fin n → A)

section Labels
variable {ι : Type*} [Fintype ι] (y : ι → A)

def elem (k : ℕ) : A := aeval y (esymm ι R k)

theorem rowPoly_eval (j : ι) (k : ℕ) :
    (rowPoly (elem R y) k).eval (-y j) = aeval y (pderiv j (esymm ι R (k+1))) := by
  classical
  induction k with
  | zero => rw [rowPoly,Polynomial.eval_one,partial_zero,map_one]
  | succ k ih =>
    rw [rowPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
      ih,partial_succ,map_add,map_mul,map_neg,aeval_X]
    rfl

/-- For a finite set of root labels, the choice of an ordering sets the
column order and hence determines the sign. -/
theorem det_labelled (e : Fin n ≃ ι) :
    (Matrix.of fun (i j : Fin n) =>
      aeval y (pderiv (e j) (esymm ι R (i.val+1)))).det =
      (Matrix.vandermonde (fun j => -y (e j))).det := by
  rcases subsingleton_or_nontrivial A with h|h
  · exact Subsingleton.elim _ _
  rw [Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde (fun j => -y (e j))
    (fun i => rowPoly (elem R y) i.val) (fun i => (rowPoly_degree _ i.val).1)
    (fun i => (rowPoly_degree _ i.val).2), ← Matrix.det_transpose (Matrix.of _)]
  apply congrArg Matrix.det
  ext i j
  exact (rowPoly_eval R y (e i) j.val).symm

end Labels

/-- Rows correspond to degrees 1 through n, columns to the ordered roots. -/
def jac : Matrix (Fin n) (Fin n) A :=
  Matrix.of fun i j => aeval x (pderiv j (esymm (Fin n) R (i.val+1)))

theorem det_jac : (jac R x).det = (Matrix.vandermonde (-x)).det :=
  det_labelled R x (Equiv.refl _)

theorem det_jac_product : (jac R x).det = ∏ i, ∏ j ∈ Ioi i, (x i - x j) := by
  rw [det_jac, Matrix.det_vandermonde]
  simp only [Pi.neg_apply,neg_sub_neg]

theorem jac_neg (i j : Fin n) :
    jac R (-x) i j = (-1) ^ i.val * jac R x i j := by
  simp only [jac,Matrix.of_apply,pderiv_esymm,omitted,map_sum,map_prod,aeval_X,Pi.neg_apply,mul_sum]
  apply sum_congr rfl
  intro S hS
  rw [prod_neg, (mem_powersetCard.mp hS).2]

/-- The signed coefficient of degree n-i-1 in the monic root polynomial. -/
def coeffPoly (n : ℕ) (i : Fin n) : MvPolynomial (Fin n) R :=
  (-1) ^ (i.val+1) * esymm (Fin n) R (i.val+1)

theorem eval_coeffPoly (i : Fin n) :
    aeval x (coeffPoly R n i) =
      (∏ j, (Polynomial.X - Polynomial.C (x j))).coeff (n-(i.val+1)) := by
  rw [coeffPoly,map_mul,map_pow,map_neg,map_one,aeval_esymm_eq_multiset_esymm]
  have h := Multiset.prod_X_sub_C_coeff ((univ : Finset (Fin n)).val.map x)
    (k := n - (i.val+1)) (by simp)
  rw [Multiset.card_map,Finset.card_val,card_univ,Fintype.card_fin,
    Nat.sub_sub_self (show i.val + 1 ≤ n from i.isLt),Multiset.map_map] at h
  exact h.symm

def signed : Matrix (Fin n) (Fin n) A :=
  Matrix.of fun i j => aeval x (pderiv j (coeffPoly R n i))

theorem signed_eq : signed R x = - jac R (-x) := by
  ext i j
  have h : pderiv j ((-1 : MvPolynomial (Fin n) R) ^ (i.val+1)) = 0 := by
    rw [pderiv_pow,map_neg,pderiv_one,neg_zero,mul_zero]
  rw [signed,Matrix.of_apply,Matrix.neg_apply,jac_neg,coeffPoly,pderiv_mul,h,zero_mul,
    zero_add,map_mul,map_pow,map_neg,map_one,pow_succ]
  simp [jac]

theorem det_signed : (signed R x).det = (-1) ^ n * (Matrix.vandermonde x).det := by
  rw [signed_eq, Matrix.det_neg, det_jac, neg_neg, Fintype.card_fin]

/-- The universal identity before evaluating the root variables. -/
theorem det_formal (n : ℕ) :
    (Matrix.of fun (i j : Fin n) => pderiv j (esymm (Fin n) R (i.val+1))).det =
      ∏ i, ∏ j ∈ Ioi i, ((X i : MvPolynomial (Fin n) R) - X j) := by
  simpa only [jac,aeval_X_left_apply] using
    det_jac_product R (X : Fin n → MvPolynomial (Fin n) R)

end Interpolation
end RPH.VietaJacobian
