module

public import RPH.CoefficientElementary

@[expose] public section


/-! Integrality of all roots, their inverses and their power lifts.
No discriminant is inverted. -/
noncomputable section
open scoped Classical
open Polynomial RPH.Groups RPH.FreeClosure
namespace RPH.Coefficient
variable {s d N : ℕ} {I : Type} [Fintype I] {k R : Type}
  [CommRing k] [CommRing R] [Nontrivial R] [Algebra k R]

theorem root_integral (B : Subalgebra k R) (x : I → R)
    (h : ∀ j, first (Fintype.card I) x j ∈ B) (i : I) :
    IsIntegral B (x i) := by
  let v : Fin (Fintype.card I) → B := fun j => ⟨_,h j⟩
  have hm := (Joint.shape (Fintype.card_pos_iff.mpr ⟨i⟩) v).1
  have he : (monicFamily v).map (algebraMap B R) = ∏ i, (X+C (x i)) := by
    rw [monic_map]
    exact vieta x
  have hn : IsIntegral B (-x i) := by
    refine ⟨_,hm,?_⟩
    rw [eval₂_eq_eval_map,he,eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  exact neg_neg (x i) ▸ hn.neg

theorem power_integral (B : Subalgebra k R) (hn : 0 < N) (x : I → R)
    (h : ∀ j, first (Fintype.card I) x j ∈ B)
    (a : R) (ha : a ∈ B) (hm : a * (∏ i, x i) = 1)
    (i : I) (y : Rˣ) (hy : (↑(y ^ N) : R) = x i) :
    IsIntegral B (y : R) ∧ IsIntegral B (y⁻¹ : Rˣ).val := by
  have hx := root_integral B _ h
  constructor
  · apply IsIntegral.of_pow hn
    rw [← Units.val_pow_eq_pow_val,hy]
    exact hx i
  have hi : IsIntegral B a := isIntegral_algebraMap (x := (⟨a,ha⟩ : B))
  have ht : IsIntegral B (a * ∏ j ∈ Finset.univ.erase i, x j) :=
    hi.mul (IsIntegral.prod _ fun j _ => hx j)
  have he : a * (∏ j ∈ Finset.univ.erase i, x j) = (y⁻¹ : Rˣ).val ^ N := by
    apply (y ^ N).isUnit.mul_left_inj.mp
    rw [← Units.val_pow_eq_pow_val,inv_pow,Units.inv_mul,mul_assoc,hy,
      Finset.prod_erase_mul _ x (Finset.mem_univ i),hm]
  exact IsIntegral.of_pow hn (he ▸ ht)

theorem quadratic (w : R) :
    (X ^ 2 - C w * X + 1 : R[X]).Monic ∧
    (X ^ 2 - C w * X + 1 : R[X]).natDegree = 2 := by
  have he : (X ^ 2 - C w * X + 1 : R[X]) = monicFamily ![-w,1] := by
    simp [monicFamily,Fin.sum_univ_two]
    ring
  rw [he]
  exact Joint.shape (by decide) _

theorem pair_integral (B : Subalgebra k R) (hn : 0 < N) (v : Rˣ)
    (hw : IsIntegral B (side N v)) : IsIntegral B (v : R) := by
  let T := integralClosure B R
  let w : T := ⟨_,hw⟩
  apply IsIntegral.of_pow hn
  apply isIntegral_trans (A := T)
  refine ⟨_,(quadratic w).1,?_⟩
  rw [eval₂_add,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,eval₂_one,← Units.val_pow_eq_pow_val]
  change (↑(v ^ N) : R)^2 - (↑(v ^ N) + ↑((v ^ N)⁻¹)) * ↑(v ^ N) + 1 = 0
  rw [add_mul,Units.inv_mul]
  ring

theorem both_integral (B : Subalgebra k R) (hn : 0 < N) (v : Rˣ)
    (hw : IsIntegral B (side N v)) :
    IsIntegral B (v : R) ∧ IsIntegral B (v⁻¹ : Rˣ).val := by
  refine ⟨pair_integral B hn v hw,pair_integral B hn _ ?_⟩
  rw [side,inv_pow,inv_inv,add_comm]
  exact hw

end RPH.Coefficient
