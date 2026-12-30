module

public import RPH.GenericBack
public import RPH.SparseMixedSystem

@[expose] public section


/-! The projected torus coordinates and the rank condition of Part II. -/
noncomputable section
open NumberField RPH.Projection RPH.Laurent RPH.GenericLaurent
namespace RPH.SimplePrime
variable {K : Type} [Field K] [NumberField K] {k c p l : ℕ}
    {a : ℕ → Fin k → ℝ} (f : LocalFrame a K) (P : Split (f.W c) p l)

def rows (j : Fin p) : Sparse.R f.s :=
  ∑ u ∈ f.support, algebraMap ℂ (Sparse.R f.s) (f.incl (f.projected P.π c u j)) * torusMon ℂ 0 u

def RowsRobust : Prop := Sparse.Robust (Sparse.grad ∘ rows f P)

end RPH.SimplePrime
