module

public import RPH.StandardFibres

@[expose] public section


/-! Dominance up to the endpoint, and the fixed-product parameter
before taking powers. -/
noncomputable section
open scoped Classical
namespace RPH.SumFibres
open Coordinate Newton
variable (F : Type) [Field F] [CharZero F] {s d N : ℕ}

theorem free_dominant (hd : d ≤ s) (hn : 0 < N) :
    AlgebraicIndependent F (moments d (vars F s N)) := by
  rw [← map_free (algebraMap ℚ F)]
  apply RegularConstants.independent_up _ (algebraMap ℚ ℂ)
  rw [map_free]
  exact independent_of_le (same_algebra (StandardSums.free s N) d).ge
    (Dominance.dom_free hn hd)

theorem product_dominant (hd : d ≤ s) (hn : 0 < N) (c : F) :
    AlgebraicIndependent F (moments d (fixed s N c)) := by
  obtain ⟨B,_,σ,h⟩ := coefficient c
  let a : B := ⟨c,h⟩
  have he : B.val.toRingHom a = c := rfl
  rw [← he,← map_product]
  apply RegularConstants.independent_up _ σ
  rw [map_product]
  exact independent_of_le (same_algebra (StandardSums.product s N (σ a)) d).ge
    (Dominance.dom_product hn hd _)

theorem pair_dominant (hd : d ≤ s) (hn : 0 < N) :
    AlgebraicIndependent F (paired F s d N) := by
  rw [← map_pair (algebraMap ℚ F)]
  apply RegularConstants.independent_up _ (algebraMap ℚ ℂ)
  rw [map_pair]
  let v := StandardSums.free s N
  have hv : ∀ i, v i ≠ 0 := fun i => pow_ne_zero N (coord_ne i)
  exact independent_of_le (Reciprocal.same_algebra v hv d).ge
    (independent_of_le (same_algebra (Reciprocal.sides v) d).ge
      (Dominance.dom_pair hn hd))

omit [CharZero F] in
theorem fixed_power (ρ : F) : (fun i => fixed s 1 ρ i ^ N) = fixed s N (ρ ^ N) := by
  funext i
  cases i with
  | inl i => simp [fixed,vars]
  | inr u => simp [fixed,vars,div_pow,Finset.prod_pow]

theorem lifted_product (hd : d < s) (hn : 0 < N) (ρ c : F)
    (h : ρ ^ N = c) (hc : c ≠ 0) :
    Good (moments d (fun i => fixed s 1 ρ i ^ N)) := by
  rw [fixed_power,h]
  exact product F hd hn c hc

end RPH.SumFibres

