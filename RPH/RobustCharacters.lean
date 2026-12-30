module

public import RPH.SparseEvaluateRank

@[expose] public section


/-! The number of independent coordinates and logarithmic rank are
unchanged by a choice of generators of the character lattice. -/
noncomputable section
open scoped Classical
open Finset Multiplicative
namespace RPH.Sparse
variable {s d J N : ℕ} {I K : Type} [Field K] [Algebra ℂ K]

theorem phase_add (u v : Fin s → ℤ) :
    vecMon (u+v) 1 1 = vecMon u 1 1 * vecMon v 1 1 := by
  rw [phase_eq,phase_eq,phase_eq,ofAdd_add,map_mul]

theorem phase_enough (w : I → Fin s → ℤ) (hw : ⊤ ≤ Submodule.span ℤ (Set.range w))
    (φ : R s →ₐ[ℂ] K) (hy : Enough (s-1) (vv φ)) :
    Enough (s-1) (fun i => φ (vecMon (w i) 1 1)) := by
  intro t ht
  let T := generated t
  have h (u : Fin s → ℤ) : IsAlgebraic T (φ (vecMon u 1 1)) := by
    have hu := hw (show u ∈ (⊤ : Submodule ℤ (Fin s → ℤ)) from trivial)
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact ht i
    | zero =>
      rw [phase_eq,ofAdd_zero,map_one,map_one]
      exact isAlgebraic_one
    | add x y _ _ hx hy =>
      rw [phase_add,map_mul]
      exact hx.mul hy
    | smul n x _ hx =>
      have e : φ (vecMon (n • x) 1 1) = φ (vecMon x 1 1)^n := by
        rw [phase_eq,ofAdd_zsmul]
        change φ (vecMon x n 1) = _
        rw [evaluate_vec,map_one,one_mul]
      rw [e,← mem_algebraicClosure_iff]
      exact zpow_mem (mem_algebraicClosure_iff.mpr hx) n
  apply hy t
  intro i
  rw [vv,← phase_standard]
  exact h _

omit [Algebra ℂ K] in
theorem basis_cast (w : Fin s → Fin s → ℤ) (hw : ⊤ ≤ Submodule.span ℤ (Set.range w)) :
    LinearIndependent K (fun i j => (w i j : K)) := by
  let S := Submodule.span K (Set.range fun i j => (w i j : K))
  have h (u : Fin s → ℤ) : (fun j => (u j : K)) ∈ S := by
    have hu := hw (show u ∈ (⊤ : Submodule ℤ (Fin s → ℤ)) from trivial)
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact Submodule.subset_span ⟨i,rfl⟩
    | zero => simp only [Pi.zero_apply,Int.cast_zero]; exact S.zero_mem
    | add x y _ _ hx hy =>
      convert S.add_mem hx hy using 1
      funext i
      simp
    | smul n x _ hx =>
      convert S.smul_mem (n : K) hx using 1
      funext i
      simp
  apply linearIndependent_of_top_le_span_of_card_eq_finrank _ (by simp)
  intro x _
  have he : x = ∑ j, x j • (fun i => ((standard j i : ℤ) : K)) := by
    funext i
    simp [standard,Finset.sum_apply,Pi.single_apply]
  rw [he]
  exact S.sum_mem fun j _ => S.smul_mem _ (h _)

end RPH.Sparse
