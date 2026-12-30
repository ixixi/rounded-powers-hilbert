module

public import RPH.CoverScheme

@[expose] public section


/-! Passage from affine charts to schemes and comparison of the two
presentations of thin subsets of the integer lattice. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Module
open scoped Classical
namespace RPH.Covers
variable {k : ℕ} {K A L : Type} [Field K] [CommRing A] [IsDomain A] [Field L]
  [Algebra (Params k K) A] [Algebra.FiniteType (Params k K) A]
  [Algebra A L] [IsFractionRing A L]
  [Algebra (Functions k K) L] [FiniteDimensional (Functions k K) L]
local notation "R₀" => Params k K
local notation "T₀" => Functions k K
local notation "B₀" => CommRingCat.of (Params k K)
local notation "X₀" => Spec (CommRingCat.of A)

set_option maxHeartbeats 800000 in
theorem chart_image (ht : (algebraMap A L).comp (algebraMap R₀ A) =
    (algebraMap T₀ L).comp (algebraMap R₀ T₀)) (hd : 2 ≤ finrank T₀ L) :
    Thin K (points k K A) := by
  let u : B₀ ⟶ CommRingCat.of A := CommRingCat.ofHom (algebraMap R₀ A)
  let f := Spec.map u
  have : LocallyOfFiniteType f := by
    apply HasRingHomProperty.Spec_iff.mpr
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  let _ : Algebra A (X₀).functionField := instAlgebraCarrierFunctionFieldSpec (.of A)
  have : IsFractionRing A (X₀).functionField := functionField_isFractionRing_of_affine (.of A)
  let e : L ≃ₐ[A] (X₀).functionField :=
    IsLocalization.algEquiv (nonZeroDivisors A) L (X₀).functionField
  let _ : Algebra T₀ (X₀).functionField := (e.toRingHom.comp (algebraMap T₀ L)).toAlgebra
  let E : L ≃ₗ[T₀] (X₀).functionField :=
    { e.toRingEquiv.toEquiv with
      map_add' := map_add e
      map_smul' := fun c x => by
        simp only [RingHom.id_apply,Algebra.smul_def]
        exact map_mul e _ _ }
  have : FiniteDimensional T₀ (X₀).functionField := Module.Finite.equiv E
  refine .subset (.image f ?_ (by rwa [← E.finrank_eq])) ?_
  · unfold relative global
    rw [← Scheme.ΓSpecIso_inv_naturality]
    apply RingHom.ext
    intro x
    change algebraMap A (X₀).functionField (algebraMap R₀ A x) = e (algebraMap T₀ L (algebraMap R₀ T₀ x))
    rw [← e.commutes]
    exact congrArg e (DFunLike.congr_fun ht x)
  · rintro z ⟨p,hp⟩
    refine ⟨Spec.map (CommRingCat.ofHom p),?_⟩
    rw [show f = Spec.map u from rfl,← Spec.map_comp,← hp,CommRingCat.ofHom_comp]

theorem from_affine {S : Set (Fin k → ℤ)} (h : AffineThin K S) : Thin K S := by
  induction h with
  | closed I hi => exact .closed I hi
  | image A L ht hd => exact chart_image ht hd
  | union _ _ ih jh => exact .union ih jh
  | subset _ h ih => exact .subset ih h

theorem comparison {S : Set (Fin k → ℤ)} : Thin K S ↔ PolyThin K S :=
  ⟨Thin.to_poly,fun h => from_affine (iff_poly.mpr h)⟩

end RPH.Covers
