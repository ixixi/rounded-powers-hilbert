module

public import RPH.SparseRank
public import RPH.SparseMonomial
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section


/-! Coefficient spaces for separated, vector-valued Laurent polynomials. -/
noncomputable section
namespace RPH.Sparse
variable {I : Type} {d J : ℕ}

def mixedV (A B : Fin J → I → Fin d → ℂ) (i : I) : Submodule ℂ (Fin d → ℂ) :=
  Submodule.span ℂ (Set.range (Sum.elim (fun j => A j i) (fun j => B j i)))

def fixedV (A : Fin J → I → Fin d → ℂ) (i : I) : Submodule ℂ (Fin d → ℂ) :=
  Submodule.span ℂ (Set.range (fun j => A j i))

def Enough {I K : Type} [Field K] [Algebra ℂ K] (r : ℕ) (Y : I → K) : Prop :=
  ∀ t : Finset K, (∀ i, IsAlgebraic (IntermediateField.adjoin ℂ (↑t : Set K)) (Y i)) → r ≤ t.card

def varT {s : ℕ} (i : Fin s) : R s := mono i 1 1

end RPH.Sparse
