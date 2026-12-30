module

public import RPH.SparsePair
public import RPH.SparseSlice

@[expose] public section


/-! The fixed-product version in the rational function field. -/
noncomputable section
open scoped Classical
namespace RPH.Sparse
open Coordinate FreeClosure
variable {s d : ℕ}

theorem product_map (E : Fin d → ℕ) (b : Fin d → Fin s → ℂ) (c : Fin d → ℂ) :
    emb s ∘ Slice.sums E b c =
      fun j => (∑ i, algebraMap ℂ (F s) (b j i) * (coord i ^ E j)) +
        algebraMap ℂ (F s) (c j) * ((∏ i, coord i)⁻¹ ^ E j) := by
  funext j
  rw [Function.comp_apply,Slice.sums,map_sum,Fin.sum_univ_succ,add_comm]
  congr 1
  rw [map_mul,AlgHom.commutes,Units.val_pow_eq_pow_val,map_pow]
  simp only [Slice.point,Fin.cases_zero,Slice.extA,Option.elim_some]
  rw [← push_val,map_inv,map_prod,Units.val_inv_eq_inv_val]
  have h : ((↑(∏ i : Fin s, push (emb s) (Y i))) : F s) = ∏ i : Fin s, coord i := by
    change Units.coeHom (F s) (∏ i : Fin s, push (emb s) (Y i)) = _
    rw [map_prod]
    rfl
  rw [h]

theorem product (E : Fin d → ℕ) (he : ∀ j, 0 < E j)
    (hi : Function.Injective E) (hd : d < s)
    (A : Fin d → Fin s → ℂ) (ha : ∀ j i, A j i ≠ 0)
    (C : Fin d → ℂ) (hc : ∀ j, C j ≠ 0) :
    RegularMap (fun j => (∑ i, algebraMap ℂ (F s) (A j i) * (coord i ^ E j)) +
      algebraMap ℂ (F s) (C j) * ((∏ i, coord i)⁻¹ ^ E j)) := by
  obtain ⟨hy,hr⟩ := Slice.slice E he hi hd A ha C hc
  rw [← product_map E A C]
  have := FreeClosure.normal s
  exact ⟨hy.map' (emb_inj s),fraction_descent (Slice.sums E A C) hy hr _ rfl⟩

end RPH.Sparse
