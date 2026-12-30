module

public import RPH.OrderedGeometricPrescribed
public import RPH.OrderedGeometricRings

@[expose] public section


/-! The three tests obtained solely from the connected geometric opens. -/
noncomputable section
namespace RPH.Ordered.Geometric
open Coordinate ClosedFibres Newton FreeClosure
attribute [local instance 2000] chartAlgebra

theorem all_closed : ClosedFibres.Remaining := by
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

theorem tests : LatticeCases.Tests := remaining_iff.mp all_closed
end RPH.Ordered.Geometric
