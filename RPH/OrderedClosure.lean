module

public import RPH.OrderedProduct

@[expose] public section


/-! Relative algebraic closedness for all three families, by monodromy
on the indicated lines. -/
noncomputable section
open scoped Classical
namespace RPH.Ordered
open Coordinate ClosedFibres Newton FreeClosure
attribute [local instance 2000] chartAlgebra
variable {s d N : ℕ}

theorem ordinary_closed (b : Bool) (hd : d ≤ s) (hs : 2 ≤ s+1) (hn : 0 < N)
    (w : Fin (s+1) → F (s+1)) (he : emb (s+1) ∘ (project b N ∘ Y) = w)
    (hi : AlgebraicIndependent ℂ (topE (s+1) w)) : Closed (topE d w) := by
  have := normal (s+1)
  refine generic_descent (R := A (s+1)) (by omega) _ w he hi ?_ ?_
  · intro i
    exact IntermediateField.subset_adjoin _ _ ⟨Fin.castLE (Fintype.card_fin _).le i,rfl⟩
  intro p hp K _ _ e f g π h
  refine ordinary_transfer b hd hs hn _ rfl p hp e (f.comp (emb _)) (g.comp (emb _)) ?_ π ?_
  · rw [topE_map,show ⇑(f.comp (emb _)) ∘ (project b N ∘ Y) = f ∘ w by rw [← he];rfl,
      ← topE_map]
    exact hi.map' f.injective
  intro i
  rw [← he] at h
  exact h i

theorem product_closed (hd : d ≤ s) (hn : 0 < N) (ρ : ℂˣ) :
    Closed (topE d (StandardSums.product (s+1) N ↑(ρ ^ N))) := by
  have := normal (s+1)
  let w := StandardSums.product (s+1) N ↑(ρ ^ N)
  have hi : AlgebraicIndependent ℂ (topE (s+1) w) := Dominance.dom_product hn le_rfl _
  refine generic_descent (R := A (s+1)) (by omega)
    (prodVars (s+1) N ρ) w (product_map _ _ _) hi ?_ ?_
  · intro j
    by_cases hj : j.val < s+1
    · exact IntermediateField.subset_adjoin _ _ ⟨⟨j.val,hj⟩,rfl⟩
    have hc : Fintype.card (Index (s+1)) = s+1+1 := by simp [Index]
    have h := j.isLt
    have he : j.val+1 = Fintype.card (Index (s+1)) := by omega
    rw [he,Dominance.top_coefficient]
    unfold w
    rw [Dominance.product_coefficient]
    exact IntermediateField.algebraMap_mem _ _
  intro p hp K _ _ e f g π h
  refine product_transfer hd hn ρ p hp e (f.comp (emb _)) (g.comp (emb _)) ?_ π ?_
  · rw [topE_map,show ⇑(f.comp (emb _)) ∘ prodVars (s+1) N ρ = f ∘ w by
      unfold w;rw [← product_map];rfl,← topE_map]
    exact hi.map' f.injective
  intro i
  unfold w at h
  rw [← product_map] at h
  exact h i

theorem remaining : ClosedFibres.Remaining := by
  intro n d N hd h hn
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  refine ⟨?_,?_,?_⟩
  · refine ordinary_closed false (by omega) (by omega) hn
      (StandardSums.free (s+1) N) ?_ (Dominance.dom_free hn le_rfl)
    funext i
    change emb _ (↑((Y i)^N)) = Coordinate.coord i ^ N
    rw [Units.val_pow_eq_pow_val,map_pow,emb_Y]
  · intro c hc
    obtain ⟨ρ,hρ⟩ := unit_root hn (Units.mk0 c hc)
    have he : (↑(ρ ^ N) : ℂ) = c := by rw [hρ]; rfl
    rw [← he]
    exact product_closed (by omega) hn ρ
  · refine ordinary_closed true (by omega) (by omega) hn
      (Reciprocal.sides (StandardSums.free (s+1) N)) ?_ (Dominance.dom_pair hn le_rfl)
    funext i
    change emb _ (side N (Y i)) = _
    rw [side_map,side,Units.val_inv_eq_inv_val,Units.val_pow_eq_pow_val,push_val,emb_Y]
    rfl

theorem tests : LatticeCases.Tests := remaining_iff.mp remaining
end RPH.Ordered
