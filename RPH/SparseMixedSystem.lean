module

public import RPH.SparseMixedDefs
public import RPH.SparseCurl
public import RPH.SparseWidth

@[expose] public section


/-! Row-rank conditions and constant linear combinations for the general separated family. -/
noncomputable section
open scoped Classical
open RPH.Laurent AddMonoidAlgebra Finset
namespace RPH.Sparse

variable {s d : ℕ}

def dotQ (q : Fin d → R s) (v : Fin d → ℂ) : R s :=
  ∑ j, q j * algebraMap ℂ (R s) (v j)

abbrev Fr (s : ℕ) := FractionRing (R s)

def vv {K : Type} [Field K] [Algebra ℂ K] (φ : R s →ₐ[ℂ] K) (i : Fin s) : K := φ (varT i)

/-- Every point with at most one relation has full row rank. -/
def Robust (J : Fin d → Fin s → R s) : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℂ K] (φ : R s →ₐ[ℂ] K), Enough (s-1) (vv φ) →
    ∀ L : Fin d → K, (∀ i, (∑ j, L j * φ (J j i)) = 0) → ∀ j, L j = 0

/-- Column vectors, given by applying all the coefficient rows to one variable. -/
def evalJac {K I : Type} [Field K] [Algebra ℂ K] {J : ℕ} (N : ℕ)
    (A B : Fin J → I → Fin d → ℂ) (Y : I → K) (i : I) (j : Fin d) : K :=
  ∑ k : Fin J, (algebraMap ℂ K (((N*(k.val+1) : ℕ) : ℂ) * A k i j) * (Y i)^(N*(k.val+1)) +
    algebraMap ℂ K (-((N*(k.val+1) : ℕ) : ℂ) * B k i j) * ((Y i)⁻¹)^(N*(k.val+1)))

end RPH.Sparse
