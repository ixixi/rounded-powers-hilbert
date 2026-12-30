module

public import RPH.FreeClosureAll
public import RPH.JointModel

@[expose] public section


/-! Elementary coefficients over an arbitrary ring. The polynomial with
coefficients E has roots -x, which avoids alternating signs throughout. -/
noncomputable section
open scoped Classical
open Polynomial RPH.Groups RPH.FreeClosure
namespace RPH.Coefficient
variable {s d N : ℕ} {I : Type} [Fintype I] {R : Type} [CommRing R]

def elem (x : I → R) (j : ℕ) : R :=
  ∑ t ∈ Finset.univ.powersetCard j, ∏ i ∈ t, x i

def first (d : ℕ) (x : I → R) (j : Fin d) := elem x (j.val + 1)

theorem first_eq_topE [Algebra ℂ R] (x : I → R) :
    first d x = topE d x := by
  funext i
  simp only [first,elem,topE,MvPolynomial.esymm,MvPolynomial.aeval_sum,
    MvPolynomial.aeval_prod,MvPolynomial.aeval_X]

theorem last (x : I → R) : elem x (Fintype.card I) = ∏ i, x i := by
  simp [elem, ← Finset.card_univ,Finset.powersetCard_self]

theorem vieta (x : I → R) :
    monicFamily (first (Fintype.card I) x) = ∏ i, (X + C (x i)) := by
  have h : monicFamily (fun i : Fin (Fintype.card I) =>
      MvPolynomial.esymm I R (i.val+1)) =
      ∏ i : I, (X + C (MvPolynomial.X i)) := by
    rw [MvPolynomial.prod_C_add_X_eq_sum_esymm,Finset.sum_range_succ',
      ← Fin.sum_univ_eq_sum_range, add_comm]
    simp [monicFamily,MvPolynomial.esymm_zero]
  have H := congrArg (Polynomial.map (MvPolynomial.aeval (R := R) x).toRingHom) h
  simp only [monic_map,Polynomial.map_prod,Polynomial.map_add,Polynomial.map_C,
    Polynomial.map_X,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,MvPolynomial.esymm,
    MvPolynomial.aeval_sum,MvPolynomial.aeval_prod,MvPolynomial.aeval_X] at H
  exact H

theorem coeff_eq (hc : Fintype.card I = d) (x : I → R) (v : Fin d → R)
    (h : monicFamily v = ∏ i, (X + C (x i))) : first d x = v := by
  subst d
  have he := (vieta x).trans h.symm
  funext i
  rw [← Joint.coeff_family (first _ x) i,he,Joint.coeff_family]

theorem order (π : Equiv.Perm I) (x : I → R) : first d (x ∘ π) = first d x := by
  funext j
  have h : ∀ i : Fin (Fintype.card I), elem (x ∘ π) (i.val+1) = elem x (i.val+1) := by
    have he := coeff_eq rfl (x ∘ π) (first (Fintype.card I) x)
      ((vieta x).trans (Equiv.prod_comp π (fun i => X + C (x i))).symm)
    exact fun i => congrFun he i
  by_cases hj : j.val < Fintype.card I
  · exact h ⟨j.val,hj⟩
  have ht : Finset.univ.powersetCard (j.val+1) = (∅ : Finset (Finset I)) :=
    Finset.powersetCard_eq_empty.mpr (by rw [Finset.card_univ]; omega)
  simp only [first,elem,ht,Finset.sum_empty]

end RPH.Coefficient
