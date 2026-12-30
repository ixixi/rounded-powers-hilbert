module

public import RPH.OrderedSmallFieldCases
public import RPH.OrderedSmallFieldCompare

@[expose] public section


/-! The three systems of §8.3, with the fixed product prescribed before
choosing its lift. All remaining coefficients are independent over the
embedded algebraic closure, and the same localization works on each side. -/
noncomputable section
namespace RPH.Ordered.SmallField
open Geometric FreeClosure Coordinate ClosedFibres Newton
attribute [local instance 2000] chartAlgebra
variable {d s N : ℕ}

set_option maxHeartbeats 900000 in
theorem systems (hd : d ≤ s+1) (hn : 0 < N) :
    ∃ l : ℂˣ, l^N = -1 ∧
    Realized hd (topE (s+1) (project false N ∘ @Y (s+1)))
      (topE (s+1) (StandardSums.free (s+1) N)) l 1 N false false ∧
    (∀ c : ℂ, c ≠ 0 → ∃ ρ : ℂˣ, (↑(ρ^N) : ℂ) = c ∧
      Realized hd (topE (s+1) (prodVars (s+1) N ρ))
        (topE (s+1) (StandardSums.product (s+1) N c)) l ρ N true false) ∧
    Realized hd (topE (s+1) (project true N ∘ @Y (s+1)))
      (topE (s+1) (Reciprocal.sides (StandardSums.free (s+1) N))) l 1 N false true := by
  obtain ⟨l,hl⟩ := unit_root hn (-1)
  refine ⟨l,hl,?_,?_,?_⟩
  · refine ordinary_data false hd hl (StandardSums.free (s+1) N) ?_
      (Dominance.dom_free hn le_rfl)
    funext i
    change emb _ (↑((Y i)^N)) = Coordinate.coord i ^ N
    rw [Units.val_pow_eq_pow_val,map_pow,emb_Y]
  · intro c hc
    obtain ⟨ρ,hρ⟩ := unit_root hn (Units.mk0 c hc)
    have he : (↑(ρ ^ N) : ℂ) = c := by rw [hρ]; rfl
    refine ⟨ρ,he,?_⟩
    rw [← he]
    exact product_data hd hn hl ρ
  · refine ordinary_data true hd hl (Reciprocal.sides (StandardSums.free (s+1) N)) ?_
      (Dominance.dom_pair hn le_rfl)
    funext i
    change emb _ (side N (Y i)) = _
    rw [side_map,side,Units.val_inv_eq_inv_val,Units.val_pow_eq_pow_val,push_val,emb_Y]
    rfl

end RPH.Ordered.SmallField
