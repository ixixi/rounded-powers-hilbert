module

public import RPH.OrderedGeometricOpen

@[expose] public section


/-! A generic complex point. Its field isomorphism need not fix the old constants. -/
noncomputable section
open MvPolynomial
namespace RPH.Ordered.Geometric
variable {s d : ℕ} {A L : Type} [CommRing A] [IsDomain A] [Field L]
  [Algebra ℂ A] [Algebra ℂ L] [Algebra A L] [IsScalarTower ℂ A L] [IsFractionRing A L]

open Cardinal Coordinate in
theorem complex_point (n : ℕ) : Nonempty (AlgebraicClosure (F n) ≃+* ℂ) := by
  let K := AlgebraicClosure (F n)
  have hu : ℵ₀ < #ℂ := by rw [mk_complex]; exact aleph0_lt_continuum
  have hk : #ℂ ≤ #K := mk_le_of_injective (algebraMap ℂ K).injective
  have he : #K = #ℂ := le_antisymm
    ((Algebra.IsAlgebraic.cardinalMk_le_max (F n) K).trans
      (max_le (function_card n) hu.le)) hk
  exact IsAlgClosed.ringEquiv_of_equiv_of_charZero (hu.trans_le hk) (Cardinal.eq.mp he)

theorem lift_constants (T : Type) [Field T] (f : T →+* ℂ) :
    ∃ σ : AlgebraicClosure T →+* ℂ, σ.comp (algebraMap T _) = f := by
  let _ := f.toAlgebra
  let σ : AlgebraicClosure T →ₐ[T] ℂ := IsAlgClosed.lift
  exact ⟨σ.toRingHom,RingHom.ext σ.commutes⟩

theorem reduction (hd : d ≤ s) (x : Fin s → A) (z : Fin s → L)
    (he : (algebraMap A L) ∘ x = z) (hi : AlgebraicIndependent ℂ z)
    (κ : L →+* ℂ) (r : Params s ℂ) (hr : r ≠ 0) :
    Reduction (IntermediateField.adjoin ℂ (Set.range (z ∘ Fin.castLE hd))) L
      (aeval x).toRingHom hd r (κ.comp (aeval z).toRingHom) := by
  let T := IntermediateField.adjoin ℂ (Set.range (z ∘ Fin.castLE hd))
  have hi' := hi.comp _ (Fin.castLE_injective hd)
  obtain ⟨j,hj,hj'⟩ := initial _ hi'
  have ha : (algebraMap A L).comp (aeval (R := ℂ) x).toRingHom = (aeval z).toRingHom := by
    rw [← he]
    exact congrArg AlgHom.toRingHom (FreeClosure.mapped_eval (IsScalarTower.toAlgHom ℂ A L) x)
  have h' : (aeval (R := ℂ) z).toRingHom.comp (first hd) = (algebraMap T L).comp j := by
    rw [hj']
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [first]
  have hm : Function.Injective (aeval (R := ℂ) x).toRingHom := by
    apply Function.Injective.of_comp (f := algebraMap A L)
    exact show Function.Injective ((algebraMap A L).comp (aeval (R := ℂ) x).toRingHom) by
      rw [ha]; exact hi
  obtain ⟨σ,hσ⟩ := lift_constants T (κ.comp (algebraMap T L))
  refine reduction_aux _ hm hd _ hr _ (κ.injective.comp
    (show Function.Injective (aeval (R := ℂ) z).toRingHom from hi)) j hj ?_ σ ?_
  · rw [← RingHom.comp_assoc,ha,h']
  rw [RingHom.comp_assoc,h',← RingHom.comp_assoc,← hσ]; rfl

end RPH.Ordered.Geometric
