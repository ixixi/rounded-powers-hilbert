module

public import RPH.RegularTensor

@[expose] public section


/-! Passing between an affine model of a generic fibre and its field.
Localization in the source of the tensor product detects integrality. -/
noncomputable section
open scoped Classical TensorProduct nonZeroDivisors
open IntermediateField AlgebraicGeometry
namespace RPH.GeometricField
variable {T L R S : Type} [Field T] [Field L] [CommRing R] [IsDomain R]
   [Field S] [Algebra T R] [Algebra T L] [Algebra T S] [Algebra R L]
   [IsScalarTower T R L] [IsFractionRing R L]

theorem localize_iff (T R L S : Type) [Field T] [Field L] [CommRing R] [IsDomain R]
    [Field S] [Algebra T R] [Algebra T L] [Algebra T S] [Algebra R L]
    [IsScalarTower T R L] [IsFractionRing R L] :
    IsDomain (R ⊗[T] S) ↔ IsDomain (L ⊗[T] S) := by
  constructor
  · intro hd
    let e := Algebra.TensorProduct.cancelBaseChange T R R L S
    apply e.toMulEquiv.isDomain_iff.mp
    let := Algebra.TensorProduct.rightAlgebra (R := R) (A := L) (B := R ⊗[T] S)
    have hl : IsLocalization (Algebra.algebraMapSubmonoid (R ⊗[T] S) R⁰)
        (L ⊗[R] (R ⊗[T] S)) := IsLocalization.tensorRight L _
    apply IsLocalization.isDomain_of_le_nonZeroDivisors _ (M :=
      Algebra.algebraMapSubmonoid (R ⊗[T] S) R⁰)
    rintro _ ⟨x,hx,rfl⟩
    have hin : Function.Injective (algebraMap R (R ⊗[T] S)) :=
      Algebra.TensorProduct.includeLeft_injective (S := R) (algebraMap T S).injective
    exact mem_nonZeroDivisors_of_ne_zero (fun h => (mem_nonZeroDivisors_iff_ne_zero.mp hx)
      ((map_eq_zero_iff _ hin).mp h))
  intro hd
  let f := IsScalarTower.toAlgHom T R L
  apply Function.Injective.isDomain (Algebra.TensorProduct.rTensor (R := T) S f)
  exact Module.Flat.rTensor_preserves_injective_linearMap f.toLinearMap
    (IsFractionRing.injective R L)

theorem affine_iff (T R L S : Type) [Field T] [Field L] [CharZero L] [CommRing R] [IsDomain R]
    [Field S] [Algebra T R] [Algebra T L] [Algebra T S] [IsAlgClosure T S] [Algebra R L]
    [IsScalarTower T R L] [IsFractionRing R L] :
    AlgebraicGeometry.IsIntegral (Spec (CommRingCat.of (R ⊗[T] S))) ↔ RelClosed T L :=
  (affine_isIntegral_iff _).trans ((localize_iff T R L S).trans (generic_iff S))

theorem coordinate_iff {s d : ℕ} (Y : Fin d → Functions s ℂ) :
    RegularMap Y ↔ AlgebraicIndependent ℂ Y ∧
      let T := adjoin ℂ (Set.range Y)
      IsDomain ((Functions s ℂ) ⊗[T] (AlgebraicClosure T)) := by
  unfold RegularMap
  dsimp only
  rw [generic_iff]
  exact and_congr_right' (forall_congr' fun x => imp_congr Iff.rfl (by
    constructor
    · exact fun h => ⟨⟨x,h⟩,rfl⟩
    · rintro ⟨y,rfl⟩; exact y.property))

end RPH.GeometricField
