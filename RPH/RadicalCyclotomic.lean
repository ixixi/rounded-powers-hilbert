module

public import RPH.RadicalGeom
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

@[expose] public section


/-! The splitting field of the unrounded geometric series, in all degrees. -/
noncomputable section
open Polynomial IntermediateField
namespace RPH.Radical

variable {q : ℚ} {d : ℕ}

theorem geometric_adjoin {L : Type} [Field L] [Algebra ℚ L] (hq : q ≠ 0) {ζ : L}
    (hζ : IsPrimitiveRoot ζ (d+1)) :
    adjoin ℚ ((geometric d q).rootSet L) = ℚ⟮ζ⟯ := by
  apply le_antisymm
  · apply adjoin_le_iff.mpr
    intro z hz
    obtain ⟨ξ,hξ,-,rfl⟩ := (geometric_root_iff hq z).mp hz
    obtain ⟨i,-,rfl⟩ := hζ.eq_pow_of_pow_eq_one hξ
    exact mul_mem (IntermediateField.algebraMap_mem _ q) (pow_mem (mem_adjoin_simple_self ℚ ζ) i)
  · apply adjoin_simple_le_iff.mpr
    by_cases h : ζ = 1
    · rw [h]; exact one_mem _
    let E := adjoin ℚ ((geometric d q).rootSet L)
    have hz : algebraMap ℚ L q * ζ ∈ E := subset_adjoin ℚ _ ((geometric_root_iff hq _).mpr
      ⟨ζ,hζ.pow_eq_one,h,rfl⟩)
    have hn : algebraMap ℚ L q ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ L).injective).mpr hq
    simpa only [inv_mul_cancel_left₀ hn] using mul_mem (inv_mem (E.algebraMap_mem q)) hz

theorem geometric_splitting {L : Type} [Field L] [Algebra ℚ L] [IsAlgClosed L]
    (hq : q ≠ 0) {ζ : L} (hζ : IsPrimitiveRoot ζ (d+1)) :
    IsSplittingField ℚ ℚ⟮ζ⟯ (geometric d q) := by
  rw [← geometric_adjoin hq hζ]
  convert! adjoin_rootSet_isSplittingField (L := L) (p := geometric d q) (IsAlgClosed.splits _) using 1
  exact Subsingleton.elim _ _

theorem cyclotomic (hq : q ≠ 0) (d : ℕ) :
    IsCyclotomicExtension {d+1} ℚ (geometric d q).SplittingField := by
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) (d+1)
  let := geometric_splitting hq hζ
  let := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  exact IsCyclotomicExtension.equiv _ _ _ (IsSplittingField.algEquiv ℚ⟮ζ⟯ (geometric d q))

theorem geometric_degree (hq : q ≠ 0) (d : ℕ) :
    Module.finrank ℚ (geometric d q).SplittingField = Nat.totient (d+1) := by
  let := cyclotomic hq d
  exact IsCyclotomicExtension.finrank _ (Polynomial.cyclotomic.irreducible_rat (Nat.succ_pos d))

end RPH.Radical
