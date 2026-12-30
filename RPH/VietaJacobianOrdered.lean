module

public import RPH.VietaJacobianUnits
public import RPH.OrderedExistence
public import RPH.Newton

@[expose] public section


/-! Coordinates from Newton's identities, and the two Jacobians on the
finite free chart representing all orderings of the roots. -/
noncomputable section
open Polynomial
namespace RPH.VietaJacobian
variable {n : ℕ} {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {p : R[X]}

theorem newton_coordinates {K : Type} [Field K] [Algebra ℂ K] (x : Fin n → K) :
    Newton.first n (Newton.E x) =
      fun i => elem ℂ x (i.val+1) := rfl

theorem ordering_jacobians {x : Fin n → A} (hx : Ordered.Represents p x) (hs : p.Separable) :
    IsUnit (jac R x).det ∧ IsUnit (signed R x).det :=
  units_of_factorization R hs hx.1

theorem exists_ordering [Nontrivial R] (hm : p.Monic) (hd : p.natDegree = n)
    (hs : p.Separable) :
    ∃ (B : Type) (_ : CommRing B) (_ : Nontrivial B) (_ : Algebra R B)
      (z : Fin n → B), Ordered.Represents p z ∧ Nonempty (Module.Basis (Fin n.factorial) R B) ∧
        Algebra.Etale R B ∧
        (∀ i : Fin n, MvPolynomial.aeval z (coeffPoly R n i) =
          algebraMap R B (p.coeff (n-(i.val+1)))) ∧
        IsUnit (jac R z).det ∧ IsUnit (signed R z).det := by
  obtain ⟨B,_,_,_,z,hz,hb,he⟩ := Ordered.exists_ordering hm hd
  exact ⟨B,inferInstance,inferInstance,inferInstance,z,hz,hb,he hs,
    coefficients_of_factorization R hz.1,ordering_jacobians hz hs⟩

end RPH.VietaJacobian
