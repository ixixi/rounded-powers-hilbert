module

public import RPH.RadicalCyclotomic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public section


/-! The sixth roots of unity, the quadratic splitting field, and the group C₂. -/
noncomputable section
open Polynomial IntermediateField
namespace RPH.Radical

variable {q : ℚ}

theorem sixth_root (w : ℂ) (hw : w^2 = -3) : IsPrimitiveRoot ((1+w)/2) 6 := by
  rw [← isRoot_cyclotomic_iff,cyclotomic_six,IsRoot.def,eval_add,eval_sub,
    eval_pow,eval_X,eval_one]
  linear_combination hw / 4

theorem sixth_adjoin (w : ℂ) : ℚ⟮(1+w)/2⟯ = ℚ⟮w⟯ := by
  apply le_antisymm <;> rw [adjoin_simple_le_iff]
  · exact div_mem (add_mem (one_mem _) (mem_adjoin_simple_self ℚ w)) (by norm_num)
  · have h := mem_adjoin_simple_self ℚ ((1+w)/2)
    have ht : (2:ℂ) ∈ ℚ⟮(1+w)/2⟯ := by norm_num
    have hh := sub_mem (mul_mem ht h) (one_mem _)
    rw [show 2*((1+w)/2) - 1 = w by ring] at hh
    exact hh

theorem geometric_quadratic (hq : q ≠ 0) (w : ℂ) (hw : w^2 = -3) :
    adjoin ℚ ((geometric 5 q).rootSet ℂ) = ℚ⟮w⟯ ∧
    IsSplittingField ℚ ℚ⟮w⟯ (geometric 5 q) := by
  rw [← sixth_adjoin w]
  exact ⟨geometric_adjoin hq (sixth_root w hw),geometric_splitting hq (sixth_root w hw)⟩

theorem geometric_cyclic (hq : q ≠ 0) :
    Module.finrank ℚ (geometric 5 q).SplittingField = 2 ∧
    Nonempty ((geometric 5 q).Gal ≃* Multiplicative (ZMod 2)) := by
  let := cyclotomic hq 5
  let := IsCyclotomicExtension.isGalois {5+1} ℚ (geometric 5 q).SplittingField
  have hd : Module.finrank ℚ (geometric 5 q).SplittingField = 2 := by
    rw [geometric_degree hq]; decide
  have hv : Nat.card (geometric 5 q).Gal = 2 :=
    (IsGalois.card_aut_eq_finrank ℚ (geometric 5 q).SplittingField).trans hd
  have hh : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    change Nat.card (ZMod 2) = 2
    rw [Nat.card_eq_fintype_card,ZMod.card]
  exact ⟨hd,⟨mulEquivOfPrimeCardEq hv hh⟩⟩

def sqrtMinusThree : ℂ := Real.sqrt 3 * Complex.I

theorem sqrtMinusThree_sq : sqrtMinusThree ^ 2 = -3 := by
  rw [sqrtMinusThree,mul_pow,Complex.I_sq,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem unrounded (m : ℕ) :
    let p := geometric 5 (((3:ℚ)/2)^m)
    IsSplittingField ℚ ℚ⟮sqrtMinusThree⟯ p ∧
      Module.finrank ℚ p.SplittingField = 2 ∧ Nonempty (p.Gal ≃* Multiplicative (ZMod 2)) :=
  ⟨(geometric_quadratic (by positivity) _ sqrtMinusThree_sq).2,geometric_cyclic (by positivity)⟩

end RPH.Radical
