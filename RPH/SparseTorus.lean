module

public import RPH.SparseMonomial
public import RPH.FreeClosureTorus

@[expose] public section


/-! The sparse power sums and the optional product coordinate, in the
Laurent presentation and in the localized polynomial presentation. -/
noncomputable section
open scoped Classical
open RPH.Laurent AddMonoidAlgebra
namespace RPH.Sparse
open FreeClosure

variable {s : ℕ} {I : Type}

def diag (s : ℕ) (m : ℤ) : R s :=
  single (toLex (toLex (fun _ => m),toLex 0)) 1

def rows (E : I → ℕ) (A B : I → Fin s → ℂ) (j : I) : R s :=
  if E j = 0 then diag s 1 else ∑ i, jac E A B j i

def dprod (s : ℕ) (m : ℤ) : FreeClosure.A s :=
  ↑((∏ i : Fin s, Y i) ^ m)

def drows (E : I → ℕ) (A B : I → Fin s → ℂ) (j : I) : FreeClosure.A s :=
  if E j = 0 then dprod s 1 else
    ∑ i, (algebraMap ℂ _ (A j i) * (↑(Y i ^ E j)) +
      algebraMap ℂ _ (B j i) * (↑((Y i ^ E j)⁻¹)))

end RPH.Sparse
