module

public import RPH.SparseEvaluation
public import RPH.SparseDifferentiate
public import RPH.SparseRankBound

@[expose] public section


/-! Rank on the torus and on its product-one slice at every point
having at most one additional algebraic relation. -/
noncomputable section
open scoped Classical
open Finset
namespace RPH.Sparse
variable {s d J : ℕ}

theorem mixed_robust (N : ℕ) (hn : 0 < N) (A B : Fin J → Fin s → Fin d → ℂ) (_hd : d < s)
    (hf : rI (mixedV A B) univ = d)
    (hr : ∀ S : Finset (Fin s), S ≠ univ → S.card + d < s + rI (mixedV A B) S) :
    Robust (grad ∘ splitRows standard N A B) := by
  intro K _ _ φ hy L hL
  let Y (i : Fin s) := φ (vecMon (standard i) 1 1)
  apply free_rank hn A B hf (by simpa using hr) Y univ _ L
  · intro i _
    simpa only [Function.comp_apply,grad_standard,evaluateV,Y] using hL i
  · intro t ht
    rw [Fintype.card_fin]
    exact hy t fun i => by simpa only [Y,phase_standard,vv] using ht i (mem_univ i)

theorem fixed_robust (N : ℕ) (hn : 0 < N) (A : Fin J → (Fin s ⊕ Unit) → Fin d → ℂ)
    (hd : d < s) (hf : rI (fixedV A) univ = d)
    (hr : ∀ S : Finset (Fin s ⊕ Unit), S ≠ univ → S.card + d < s+1 + rI (fixedV A) S) :
    Robust (grad ∘ splitRows fixedShape N A 0) := by
  intro K _ _ φ hy L hL
  let Y (i : Fin s ⊕ Unit) := φ (vecMon (fixedShape i) 1 1)
  have hp : ∏ i, Y i = 1 := by
    unfold Y
    rw [← map_prod,prod_fixed,map_one]
  have he : Enough (Fintype.card (Fin s ⊕ Unit) - 2) Y := by
    intro t ht
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_unit, Nat.add_sub_add_right]
    apply hy t
    intro i
    have h := ht (.inl i)
    change IsAlgebraic _ (φ (vecMon (standard i) 1 1)) at h
    rw [phase_standard] at h
    exact h
  let μ := ∑ j, L j * evalJac N A 0 Y (.inr ()) j
  apply constrained_rank hn A (by simpa using hd) hf (by simpa using hr) Y hp he L μ
  rintro (i | ⟨⟩)
  · have h := hL i
    simp only [Function.comp_apply,grad_fixed,map_sub,evaluateV,mul_sub,sum_sub_distrib] at h
    exact sub_eq_zero.mp h
  · rfl

end RPH.Sparse
