module

public import RPH.PointEquation

@[expose] public section


/-! Compare all points of integral schemes with polynomial tests. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Module
open scoped Classical
namespace RPH.Pointwise
open Covers (GeometricThin relative global sections sections_compat)
section Schemes
variable {k : ℕ} {K : Type} [Field K]
local notation "R₀" => Params k K
local notation "T₀" => Functions k K
local notation "B₀" => CommRingCat.of (Params k K)
local notation "Z₀" => Spec (CommRingCat.of K)
variable {X : Scheme.{0}} (f : X ⟶ Spec (.of (Params k K)))

def fibre (z : Fin k → K) : Prop :=
  ∃ y : Z₀ ⟶ X, y ≫ f = Spec.map (CommRingCat.ofHom (pointValue z))

theorem point_restrict (U : X.Opens) {z : Fin k → K}
    (y : Z₀ ⟶ X) (hy : y ≫ f = Spec.map (CommRingCat.ofHom (pointValue z))) (hU : ⊤ ≤ y ⁻¹ᵁ U) :
    let _ := (sections f U).toAlgebra
    z ∈ points k K Γ(X, U) := by
  intro
  refine ⟨(y.appLE U ⊤ hU ≫ (Scheme.ΓSpecIso (.of K)).hom).hom,?_⟩
  rw [RingHom.algebraMap_toAlgebra,sections,global,← CommRingCat.hom_comp,← CommRingCat.hom_comp]
  have he : y.appLE ⊤ ⊤ (by simp) = y.appTop := by
    exact Scheme.Hom.appLE_eq_app y
  rw [Category.assoc,Category.assoc,Scheme.Hom.map_appLE_assoc,he,
    ← Scheme.Hom.comp_appTop_assoc,hy,Scheme.ΓSpecIso_naturality]
  simp

theorem union_finite {I : Type} (S : I → Set (Fin k → K)) (h : ∀ i, Test K (S i))
    (t : Finset I) : Test K (⋃ i ∈ t, S i) := by
  induction t using Finset.induction_on with
  | empty =>
    simp
    exact .subset (.closed 1 one_ne_zero) (Set.empty_subset _)
  | @insert i t hi ih =>
    rw [Finset.set_biUnion_insert]
    exact .union (h i) ih

theorem scheme_image [AlgebraicGeometry.IsIntegral X] [CompactSpace X]
    [Algebra (Functions k K) X.functionField] [FiniteDimensional (Functions k K) X.functionField]
    (ht : relative f) (hd : 2 ≤ finrank T₀ X.functionField) :
    Test K {z | fibre f z} := by
  choose U ha hm _ using fun x : X => exists_isAffineOpen_mem_and_subset
    (TopologicalSpace.Opens.mem_top x)
  have hc : Set.univ ⊆ ⋃ x : X, (U x : Set X) := fun x _ => Set.mem_iUnion.mpr ⟨x,hm x⟩
  obtain ⟨t,ht'⟩ := isCompact_univ.elim_finite_subcover _ (fun x => (U x).isOpen) hc
  let S (x : X) := let _ := (sections f (U x)).toAlgebra
                   points k K Γ(X, U x)
  have hs (x) : Test K (S x) := by
    let _ := (sections f (U x)).toAlgebra
    have : Nonempty (U x) := ⟨⟨x,hm x⟩⟩
    have := functionField_isFractionRing_of_isAffineOpen X (U x) (ha x)
    exact image_thin (A := Γ(X, U x)) ((sections_compat f (U x)).trans ht) hd
  apply Test.subset (union_finite S hs t)
  rintro z ⟨y,hy⟩
  let o : Z₀ := (⊥ : PrimeSpectrum K)
  obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (ht' (Set.mem_univ (y o)))
  obtain ⟨hxt,hxo⟩ := Set.mem_iUnion.mp hx
  refine Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨hxt,point_restrict f (U x) y hy ?_⟩⟩
  intro v _
  have e : v = o := Subsingleton.elim _ _
  rw [e]
  exact hxo

theorem to_tests {S : Set (Fin k → K)} (h : GeometricThin K S) : Test K S := by
  induction h with
  | closed I hi => exact to_poly (.closed I hi)
  | image f ht hd => exact scheme_image f ht hd
  | union _ _ ih jh => exact .union ih jh
  | subset _ h ih => exact .subset ih h


end Schemes
section Charts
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
    GeometricThin K (points k K A) := by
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
    unfold pointValue at hp
    rw [show f = Spec.map u from rfl,← Spec.map_comp,← hp,CommRingCat.ofHom_comp]

theorem from_affine {S : Set (Fin k → K)} (h : Affine K S) : GeometricThin K S := by
  induction h with
  | closed I hi => exact .closed I hi
  | image A L ht hd => exact chart_image ht hd
  | union _ _ ih jh => exact .union ih jh
  | subset _ h ih => exact .subset ih h

theorem comparison {S : Set (Fin k → K)} : GeometricThin K S ↔ Test K S :=
  ⟨to_tests,fun h => from_affine (iff_poly.mpr h)⟩

end Charts
end RPH.Pointwise
