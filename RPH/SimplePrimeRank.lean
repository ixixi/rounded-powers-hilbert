module

public import RPH.SimplePrimeRows
public import RPH.SparseRobust
public import Mathlib.Algebra.MvPolynomial.PDeriv

@[expose] public section


/-! Extension of the height-one rank test by free affine coordinates. -/
noncomputable section
open scoped Classical
open MvPolynomial Finset RPH.Sparse
namespace RPH.SimplePrime
variable {s p l : ℕ}

abbrev Mixed (s l : ℕ) := MvPolynomial (Fin l) (Sparse.R s)

theorem prime_const {A ι : Type} [CommRing A] {a : A} (h : Prime (C (σ := ι) a)) :
    Prime a := by
  have d (x : A) (hx : C (σ := ι) a ∣ C x) : a ∣ x := by
    simpa using map_dvd (eval (0 : ι → A)) hx
  refine ⟨fun e => h.ne_zero (by rw [e,map_zero]),fun hu => h.not_isUnit (hu.map _),?_⟩
  intro x y hxy
  have hc := map_dvd (C (σ := ι)) hxy
  rw [map_mul] at hc
  exact (h.dvd_or_dvd hc).imp (d _) (d _)

/-- A nonconstant prime cannot divide the denominator of a torus minor.
At a constant prime we can reduce coefficient by coefficient. -/
theorem detect_mixed {J : Fin p → Fin s → Sparse.R s} (hr : Robust J)
    {q : Mixed s l} (hq : q = 0 ∨ Prime q) (b : Fin p → Mixed s l)
    (h : ∀ i, q ∣ ∑ j, b j * C (J j i)) (j : Fin p) : q ∣ b j := by
  obtain ⟨a,U,ha,hU⟩ := hr.combine (fun k => if k = j then 1 else 0)
  have hdiv : q ∣ b j * C a := by
    have hd : q ∣ ∑ i, C (U i) * ∑ k, b k * C (J k i) :=
      dvd_sum fun i _ => dvd_mul_of_dvd_right (h i) _
    simp only [mul_sum,mul_left_comm (C _) (b _),← map_mul] at hd
    rw [sum_comm] at hd
    simp only [← mul_sum,← map_sum,hU] at hd
    rw [sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)] at hd
    simpa using hd
  rcases hq with rfl|hq
  · exact zero_dvd_iff.mpr ((mul_eq_zero.mp (zero_dvd_iff.mp hdiv)).resolve_right
      (by simpa using ha))
  rcases hq.dvd_or_dvd hdiv with hj|hj
  · exact hj
  obtain ⟨u,_,rfl⟩ := (dvd_C_iff_exists ha).mp hj
  rw [C_dvd_iff_dvd_coeff]
  intro m
  apply hr.prime_dvd (prime_const hq) (fun k => (b k).coeff m) _ j
  intro i
  have hd := (C_dvd_iff_dvd_coeff u _).mp (h i) m
  rw [coeff_sum] at hd
  simpa only [mul_comm (b _) (C _),coeff_C_mul,mul_comm (J _ _)] using hd

variable {A B M : Type} [CommRing A] [CommRing B]

def onCoeffs (M : Type) (d : A →+ B) :
    AddMonoidAlgebra A M →+ AddMonoidAlgebra B M where
  toFun x := AddMonoidAlgebra.ofCoeff (x.coeff.mapRange d (map_zero d))
  map_zero' := AddMonoidAlgebra.ext (Finsupp.mapRange_zero (hf := map_zero d))
  map_add' x y := AddMonoidAlgebra.ext (Finsupp.mapRange_add (hf := map_zero d) (map_add d) x.coeff y.coeff)

theorem onCoeffs_single (d : A →+ B) (m : M) (a : A) :
    onCoeffs M d (AddMonoidAlgebra.single m a) = AddMonoidAlgebra.single m (d a) :=
  AddMonoidAlgebra.ext (Finsupp.mapRange_single (hf := map_zero d) (a := m) (b := a))

def torusD (i : Fin s) : Mixed s l →+ Mixed s l := onCoeffs _ (euler i)

theorem torusD_monomial (i : Fin s) (m : Fin l →₀ ℕ) (a : Sparse.R s) :
    torusD i (monomial m a) = monomial m (euler i a) := onCoeffs_single _ _ _

theorem torusD_mul (i : Fin s) (x y : Mixed s l) :
    torusD i (x * y) = torusD i x * y + x * torusD i y := by
  induction x using MvPolynomial.induction_on' with
  | add x z hx hz => rw [add_mul,map_add,map_add,hx,hz]; ring
  | monomial m a =>
    induction y using MvPolynomial.induction_on' with
    | add y w hy hw => rw [mul_add,map_add,map_add,hy,hw]; ring
    | monomial n b =>
      simp only [monomial_mul_monomial,torusD_monomial,euler_mul,map_add]
      rw [add_comm,mul_comm b]

theorem torusD_C (i : Fin s) (a : Sparse.R s) :
    torusD i (C a : Mixed s l) = C (euler i a) := torusD_monomial i 0 a

theorem torusD_X (i : Fin s) (j : Fin l) : torusD i (X j) = 0 := by
  change torusD i (monomial (Finsupp.single j 1) 1) = 0
  rw [torusD_monomial,← map_one (algebraMap ℂ (Sparse.R s)),euler_const,map_zero]

def partialD (i : Fin s ⊕ Fin l) : Mixed s l →+ Mixed s l :=
  Sum.elim torusD (fun j => (pderiv j).toLinearMap.toAddMonoidHom) i

theorem partialD_mul (i : Fin s ⊕ Fin l) (x y : Mixed s l) :
    partialD i (x * y) = partialD i x * y + x * partialD i y := by
  cases i with
  | inl i => exact torusD_mul i x y
  | inr i => exact pderiv_mul

end RPH.SimplePrime
