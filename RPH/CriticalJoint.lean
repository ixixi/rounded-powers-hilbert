module

public import RPH.CriticalAffine

@[expose] public section


/-! Disjoint branch loci for integer shifts of the same affine pencil. -/
noncomputable section
open Polynomial
namespace RPH.Critical

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {d : ℕ}

theorem joint_separate (hd : 2 ≤ d) (c b : Fin (d-1) → ℤ) (hc : ∀ i, c i ≠ 0)
    (v : Fin (d-1) → K) (hi : AlgebraicIndependent ℚ v) (a k u w : ℤ) (ha : a ≠ 0)
    (hu : u ≠ w) :
    let F := form d (fun i => (c i:K) * v i + b i)
    Simple F.derivative F ∧
      Disjoint (branches F a k u) (branches F a k w) := by
  have hv := affine_independent v hi c b hc
  have hs : ∀ s ∈ ({(w:ℚ)-u} : Finset ℚ), s ≠ 0 := by
    simp only [Finset.mem_singleton,forall_eq]
    exact sub_ne_zero.mpr (by exact_mod_cast hu.symm)
  have h := group hd _ hs _ hv
  refine ⟨h.1, branches_disjoint _ (by exact_mod_cast ha) ?_⟩
  simpa only [map_sub,map_intCast] using h.2.1 _ (Finset.mem_singleton_self _)

end RPH.Critical
