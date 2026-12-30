module

public import RPH.SparseMixedSystem

@[expose] public section


/-! Laurent formulas in standard coordinates. -/
noncomputable section
open scoped Classical
open RPH.Laurent AddMonoidAlgebra Finset
namespace RPH.Sparse
variable {s d J : ℕ} {I : Type}

def standard (i : Fin s) : Fin s → ℤ := Pi.single i 1

def fixedShape : Fin s ⊕ Unit → Fin s → ℤ :=
  Sum.elim standard (fun _ _ => -1)

def vecMon (u : Fin s → ℤ) (m : ℤ) (c : ℂ) : R s :=
  single (toLex (toLex (m • u),toLex 0)) c

def splitRows [Fintype I] (u : I → Fin s → ℤ) (N : ℕ) (A B : Fin J → I → Fin d → ℂ)
    (j : Fin d) : R s :=
  ∑ i, ∑ k, (vecMon (u i) ((N*(k.val+1) : ℕ) : ℤ) (A k i j) +
    vecMon (u i) (-((N*(k.val+1) : ℕ) : ℤ)) (B k i j))

end RPH.Sparse
