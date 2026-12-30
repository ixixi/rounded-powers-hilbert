module

public import RPH.GroupLine

@[expose] public section


/-! Distinct shifts cannot have a common root. A root of a lower
degree comes from the constant field, whereas a root on the new line
would make the line parameter algebraic over that field. -/
noncomputable section
open Polynomial RPH.Groups
open scoped Classical
namespace RPH.Joint
variable {n d k : ℕ}

theorem line_coprime (p q : ℂ[X]) (hq : q ≠ 0) (a b u : ℤ) (ha : a ≠ 0) :
    IsCoprime (p.map RatFunc.C + C ((a : RatFunc ℂ) * RatFunc.X +
      (b : RatFunc ℂ) + (u : RatFunc ℂ))) (q.map RatFunc.C) := by
  let L := RatFunc ℂ
  let i := algebraMap L (AlgebraicClosure L)
  let j := i.comp RatFunc.C
  apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed L (AlgebraicClosure L) _ _).mpr
  intro x
  by_contra! h
  have hq' : (q.map j).IsRoot x := by
    rw [IsRoot.def,eval_map]
    have he := h.2
    rw [aeval_def,eval₂_map] at he
    exact he
  obtain ⟨z,rfl⟩ := (IsAlgClosed.splits q).mem_range_of_isRoot hq hq'
  have he : RatFunc.C (p.eval z) + ((a : RatFunc ℂ) * RatFunc.X +
      (b : RatFunc ℂ) + (u : RatFunc ℂ)) = 0 := by
    apply i.injective
    rw [map_add,map_zero]
    have hh := h.1
    rw [aeval_def,eval₂_add,eval₂_map,eval₂_C,eval₂_at_apply] at hh
    exact hh
  have ha' : (a : RatFunc ℂ) ≠ 0 := by exact_mod_cast ha
  have hx : (RatFunc.X : RatFunc ℂ) = RatFunc.C ((-p.eval z - b - u) / a) := by
    rw [map_div₀,map_sub,map_sub,map_neg,map_intCast,map_intCast,map_intCast,eq_div_iff ha']
    linear_combination he
  apply RatFunc.transcendental_X (K := ℂ)
  rw [hx]
  exact isAlgebraic_algebraMap ((-p.eval z - b - u) / a)

end RPH.Joint
