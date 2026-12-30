module

public import Mathlib.Algebra.MvPolynomial.Cardinal
public import Mathlib.RingTheory.Algebraic.Cardinality
public import RPH.FreeClosureAll
public import RPH.ConstantMove

@[expose] public section


/-! Realizing the generic geometric points over the complex numbers.
This field isomorphism may move the original constants. -/
noncomputable section
open Cardinal
namespace RPH.Ordered
open Coordinate

theorem function_card (s : ℕ) : #(F s) ≤ #ℂ := by
  have h : #(Params s ℂ) ≤ #ℂ := by
    have hu : ℵ₀ ≤ #ℂ := aleph0_le_mk _
    exact MvPolynomial.cardinalMk_le_max.trans
      (max_le (max_le le_rfl ((lt_aleph0_of_finite _).le.trans hu)) hu)
  let f : Params s ℂ × Params s ℂ → F s :=
    fun p => algebraMap _ _ p.1 / algebraMap _ _ p.2
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective (Params s ℂ) x
    exact ⟨(p,q),rfl⟩
  refine (mk_le_of_surjective hf).trans ?_
  rw [mk_prod,lift_id]
  exact (mul_le_mul' h h).trans_eq (Cardinal.mul_eq_self (aleph0_le_mk _))

theorem over_complex {s : ℕ} (T : IntermediateField ℂ (F s)) :
    Nonempty (AlgebraicClosure T ≃+* ℂ) := by
  let K := AlgebraicClosure T
  have hu : ℵ₀ < #ℂ := by rw [mk_complex]; exact aleph0_lt_continuum
  have hk : #ℂ ≤ #K := mk_le_of_injective (algebraMap ℂ K).injective
  have he : #K = #ℂ := le_antisymm
    ((Algebra.IsAlgebraic.cardinalMk_le_max T K).trans
      (max_le ((mk_subtype_le _).trans (function_card _)) hu.le)) hk
  exact IsAlgClosed.ringEquiv_of_equiv_of_charZero (hu.trans_le hk) (Cardinal.eq.mp he)

end RPH.Ordered
