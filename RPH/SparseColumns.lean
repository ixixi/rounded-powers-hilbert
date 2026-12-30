module

public import RPH.SparseShape

@[expose] public section


/-! Columns of the logarithmic derivative of a separated family. -/
noncomputable section
open scoped Classical
open RPH.Laurent AddMonoidAlgebra Finset
namespace RPH.Sparse
variable {s d J : ℕ} {I : Type}

def V (u : I → Fin s → ℤ) (N : ℕ) (A B : Fin J → I → Fin d → ℂ)
    (i : I) (j : Fin d) : R s :=
  ∑ k, (vecMon (u i) ((N*(k.val+1) : ℕ) : ℤ) (((N*(k.val+1) : ℕ) : ℂ) * A k i j) +
    vecMon (u i) (-((N*(k.val+1) : ℕ) : ℤ)) (-((N*(k.val+1) : ℕ) : ℂ) * B k i j))

end RPH.Sparse
