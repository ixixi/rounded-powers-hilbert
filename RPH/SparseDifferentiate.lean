module

public import RPH.SparseColumns
public import RPH.SparseDescent
public import RPH.SparseRobust

@[expose] public section


/-! The Euler equations in the two charts and the descent criterion. -/
noncomputable section
open scoped Classical
open RPH.Laurent AddMonoidAlgebra Finset
namespace RPH.Sparse
variable {s d J : ℕ} {I : Type}

theorem good_of_robust (f : Fin d → R s) (hr : Robust (grad ∘ f))
    (hc : ReducibleRows (grad ∘ f)) :
    AlgebraicIndependent ℂ f ∧ ∀ h : R s, IsAlgebraic (Algebra.adjoin ℂ (Set.range f)) h →
      h ∈ Algebra.adjoin ℂ (Set.range f) := by
  have hcl : ClosedRows (grad ∘ f) := fun j i k => euler_comm i k (f j)
  have hs : Stable (grad ∘ f) := fun H v => H.direction hr hcl v
  refine ⟨hr.independent f (fun _ => rfl),fun h hh => ?_⟩
  obtain ⟨q,hq⟩ := hr.system f (fun _ => rfl) h hh
  apply descend f (fun _ => rfl) hs hc _ (fun j => Algebra.subset_adjoin
    (Set.mem_range_self _)) ⊥ h ⟨q,hq,?_⟩
  intro x hx
  rw [show x = 0 from hx]
  simp [dotQ]

theorem vecMon_scale (u : Fin s → ℤ) (m : ℤ) (c a : ℂ) :
    algebraMap ℂ (R s) a * vecMon u m c = vecMon u m (a*c) := by
  change single 0 a * single _ c = single _ _
  rw [single_mul_single,zero_add]

theorem euler_vecMon (i : Fin s) (u : Fin s → ℤ) (m : ℤ) (c : ℂ) :
    euler i (vecMon u m c) = algebraMap ℂ (R s) (u i : ℂ) * vecMon u m ((m : ℂ)*c) := by
  rw [vecMon_scale,vecMon,vecMon,euler_single]
  change single _ ((((m • u) i : ℤ) : ℂ) * c) = _
  rw [Pi.smul_apply,zsmul_eq_mul (u i) m,Int.cast_id,Int.cast_mul,mul_comm (m : ℂ),mul_assoc]

theorem grad_split [Fintype I] (u : I → Fin s → ℤ) (N : ℕ) (A B : Fin J → I → Fin d → ℂ)
    (j : Fin d) (i : Fin s) :
    grad (splitRows u N A B j) i = ∑ a, algebraMap ℂ (R s) (u a i : ℂ) * V u N A B a j := by
  simp only [grad,splitRows,V,map_sum,map_add,euler_vecMon,Int.cast_neg,Int.cast_natCast,
    mul_sum,mul_add]

theorem grad_standard (N : ℕ) (A B : Fin J → Fin s → Fin d → ℂ)
    (j : Fin d) (i : Fin s) :
    grad (splitRows standard N A B j) i = V standard N A B i j := by
  rw [grad_split,sum_eq_single_of_mem i (mem_univ i)]
  · simp [standard,← AddMonoidAlgebra.one_def]
  · intro a _ ha
    simp [standard,Ne.symm ha]

theorem grad_fixed (N : ℕ) (A : Fin J → (Fin s ⊕ Unit) → Fin d → ℂ)
    (j : Fin d) (i : Fin s) :
    grad (splitRows fixedShape N A 0 j) i =
      V fixedShape N A 0 (.inl i) j - V fixedShape N A 0 (.inr ()) j := by
  rw [grad_split,Fintype.sum_sum_type,sum_eq_single_of_mem i (mem_univ i)]
  · simp [fixedShape,standard,sub_eq_add_neg,← AddMonoidAlgebra.one_def]
  · intro a _ ha
    simp [fixedShape,standard,Ne.symm ha]

end RPH.Sparse
