module

public import RPH.SparseTransfer

@[expose] public section


/-! Relative algebraic closedness in the fraction field of the free torus,
with or without inverse powers in the sums. -/
noncomputable section
open scoped Classical
namespace RPH.Sparse
open Coordinate FreeClosure
variable {s d : ℕ}

theorem pair_map (E : Fin d → ℕ) (he : ∀ j, 0 < E j)
    (A B : Fin d → Fin s → ℂ) :
    emb s ∘ drows E A B =
      fun j => ∑ i, (algebraMap ℂ (F s) (A j i) * (coord i ^ E j) +
        algebraMap ℂ (F s) (B j i) * ((coord i)⁻¹ ^ E j)) := by
  funext j
  rw [Function.comp_apply,drows,ite_eq_right (he j).ne',map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_add,map_mul,map_mul,AlgHom.commutes,AlgHom.commutes]
  have hinv : emb s ↑((Y i ^ E j)⁻¹) = (coord i)⁻¹ ^ E j := by
    change (↑(push (emb s) ((Y i ^ E j)⁻¹)) : F s) = _
    rw [map_inv,map_pow,Units.val_inv_eq_inv_val,Units.val_pow_eq_pow_val,push_val,emb_Y,inv_pow]
  rw [hinv,Units.val_pow_eq_pow_val,map_pow,emb_Y]

theorem pair (E : Fin d → ℕ) (he : ∀ j, 0 < E j)
    (hi : Function.Injective E) (hd : d < s)
    (A : Fin d → Fin s → ℂ) (ha : ∀ j i, A j i ≠ 0) (B : Fin d → Fin s → ℂ) :
    RegularMap (fun j => ∑ i, (algebraMap ℂ (F s) (A j i) * (coord i ^ E j) +
      algebraMap ℂ (F s) (B j i) * ((coord i)⁻¹ ^ E j))) := by
  obtain ⟨hy,hc⟩ := drows_result E hi (by simpa using hd) A B ha
  rw [← pair_map E he A B]
  have := FreeClosure.normal s
  refine ⟨hy.map' (emb_inj s),fraction_descent (drows E A B) hy ?_ _ rfl⟩
  intro z hz
  have hz' := hc (Algebra.adjoin ℂ (Set.range (drows E A B)))
    (fun j => Algebra.subset_adjoin (Set.mem_range_self j))
    (fun j h => ((he j).ne' h).elim) z ((over_iff hy).mp hz)
  rw [Algebra.adjoin_range_eq_range_aeval] at hz'
  exact hz'

end RPH.Sparse
