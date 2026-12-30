module

public import RPH.Laurent

@[expose] public section


/-! Laurent coordinates and the rows of the logarithmic Jacobian. -/
noncomputable section
open scoped Classical
open RPH.Laurent AddMonoidAlgebra
namespace RPH.Sparse

abbrev R (s : ℕ) := RingOf ℂ s 0

variable {s : ℕ} {I : Type}

def atIdx (a : Fin s) (x : Exponent s 0) : ℤ := ofLex (ofLex x).1 a

def mono (i : Fin s) (e : ℤ) (c : ℂ) : R s :=
  single (toLex (toLex (Pi.single i e), toLex 0)) c

/-- A zero exponent with second coefficient zero is allowed for the product row. -/
def jac (E : I → ℕ) (A B : I → Fin s → ℂ) (j : I) (i : Fin s) : R s :=
  mono i (E j) (A j i) + mono i (-(E j : ℤ)) (B j i)

end RPH.Sparse
