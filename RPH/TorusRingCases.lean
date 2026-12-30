module

public import RPH.TorusRing

@[expose] public section


/-! Polynomial representatives of each fixed integral multiple in the
product and reciprocal models. -/
noncomputable section
open scoped Classical
namespace RPH.FreeClosure
open Coordinate Newton

attribute [local instance 2000] chartAlgebra

variable {s d N : ℕ}

theorem product_ring (hd : d ≤ s+1) (hn : 0 < N) (ρ : ℂˣ) :
    RingDescent (topE (s+2) (StandardSums.product (s+2) N ↑(ρ ^ N))) (by omega : d ≤ s+2) := by
  let w := StandardSums.product (s+2) N ↑(ρ ^ N)
  refine ring_descent (d := d) (s := s+2) (by omega)
    (prodVars (s+2) N ρ) w (product_map _ _ _)
    (Dominance.dom_product hn le_rfl _) ?_ ?_
  · intro j
    by_cases hj : j.val < s+2
    · exact IntermediateField.subset_adjoin _ _ ⟨⟨j.val,hj⟩,rfl⟩
    have hc : Fintype.card (Index (s+2)) = s+2+1 := by simp [Index]
    have h := j.isLt
    have he : j.val+1 = Fintype.card (Index (s+2)) := by omega
    rw [he,Dominance.top_coefficient]
    unfold w
    rw [Dominance.product_coefficient]
    exact IntermediateField.algebraMap_mem _ _
  · intro p hp K _ _ f g π h
    exact product_transitive hd hn ρ p hp f g π h

theorem pair_ring (s d N : ℕ) (hd : d < s) (hn : 0 < N) : 
    RingDescent (topE s (Reciprocal.sides (StandardSums.free s N))) hd.le := by
  cases s with
  | zero => omega
  | succ s =>
    let w := Reciprocal.sides (StandardSums.free (s+1) N)
    have he : emb (s+1) ∘ (side N ∘ Y) = w := by
      funext i
      rw [Function.comp_apply,Function.comp_apply,side_map,side,Units.val_inv_eq_inv_val,
        Units.val_pow_eq_pow_val,push_val,emb_Y]
      rfl
    refine ring_descent hd.le (side N ∘ Y) w he
      (Dominance.dom_pair hn le_rfl) ?_ ?_
    · intro i
      exact IntermediateField.subset_adjoin _ _ ⟨Fin.castLE (Fintype.card_fin _).le i,rfl⟩
    · intro p hp K _ _ f g π h
      exact side_transitive (by omega) hn p hp f g π h

end RPH.FreeClosure
