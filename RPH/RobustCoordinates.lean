module

public import RPH.RobustRank

@[expose] public section


/-! Apply the column rank estimates in arbitrary torus coordinates. -/
noncomputable section
open scoped Classical
open Finset Multiplicative
namespace RPH.Sparse
variable {s d J N : ℕ}

theorem robust_mixed_span (hn : 0 < N) (w : Fin s → Fin s → ℤ)
    (hw : ⊤ ≤ Submodule.span ℤ (Set.range w)) (A B : Fin J → Fin s → Fin d → ℂ)
    (hf : rI (mixedV A B) univ = d)
    (hr : ∀ S : Finset (Fin s), S ≠ univ → S.card + d < s + rI (mixedV A B) S) :
    Robust (grad ∘ splitRows w N A B) := by
  intro K _ _ φ hy L hL
  have h := Fintype.linearIndependent_iff.mp (basis_cast (K := K) w hw) _
    (split_relation w A B φ L hL)
  refine free_rank hn A B hf (by simpa using hr) (fun i => φ (vecMon (w i) 1 1))
    univ ?_ L (fun i _ => h i)
  intro t ht
  rw [Fintype.card_fin]
  exact phase_enough w hw φ hy t fun i => ht i (mem_univ i)

theorem robust_fixed_span (hn : 0 < N) (w : (Fin s ⊕ Unit) → Fin s → ℤ)
    (hw : ⊤ ≤ Submodule.span ℤ (Set.range w)) (hz : ∑ i, w i = 0)
    (A : Fin J → (Fin s ⊕ Unit) → Fin d → ℂ)
    (hd : d < s) (hf : rI (fixedV A) univ = d)
    (hr : ∀ S : Finset (Fin s ⊕ Unit), S ≠ univ → S.card + d < s+1 + rI (fixedV A) S) :
    Robust (grad ∘ splitRows w N A 0) := by
  intro K _ _ φ hy L hL
  have h := common_relation w hw hz _ (split_relation w A 0 φ L hL)
  let Y (i) := φ (vecMon (w i) 1 1)
  have hp : ∏ i, Y i = 1 := by
    simp only [Y,phase_eq]
    rw [← map_prod,← map_prod,← ofAdd_sum,hz,ofAdd_zero,map_one,map_one]
  refine constrained_rank hn A (by simpa using hd) hf (by simpa using hr) Y hp ?_ L _ h
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_unit,Nat.add_sub_add_right]
  exact phase_enough w hw φ hy

end RPH.Sparse
