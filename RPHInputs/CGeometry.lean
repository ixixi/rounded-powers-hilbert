module

public import RPHInputs.CInterface
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.Topology.Homotopy.LocallyContractible
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.AffineScheme
public import StableAdams.AlgebraicGeometry.Analytification.SimplicialScheme.SingularBisimplicialSet
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.FullyFaithful.FiniteEtaleCoveringMap
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.FullyFaithful.IsoOfHomeomorph
public import StableAdams.Geometry.RealAlgebraic.LocalContractibility.ComplexPoints

@[expose] public section


/-! Complex points of finite étale algebras over an affine complex base. -/
noncomputable section
open CategoryTheory AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories
namespace RPH.Splitting.Complex

section
variable (R : Type) [CommRing R] [Algebra ℂ R]
variable (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

private abbrev base : Over SpecC := Over.mk (specStr R)

private abbrev total : Over SpecC :=
  letI := Algebra.compHom B (algebraMap ℂ R)
  Over.mk (specStr B)

private abbrev projection : total R B ⟶ base R :=
  Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R B))) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp])

private theorem baseFiniteType [Algebra.FiniteType ℂ R] : LocallyOfFiniteType (base R).hom :=
  HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)

private theorem projectionFinite [Module.Finite R B] : IsFinite (projection R B).left :=
  (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)

private theorem projectionEtale [Algebra.Etale R B] : Etale (projection R B).left :=
  HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr inferInstance)

/-- Pull an isomorphism over Spec R back to the algebras, reversing arrows. -/
private theorem algIso (u : total R A ≅ total R B)
    (hu : u.hom ≫ projection R B = projection R A) : Nonempty (A ≃ₐ[R] B) := by
  let i : CommRingCat.of B ≅ CommRingCat.of A :=
    (Scheme.Spec.preimageIso ((Over.forget _).mapIso u)).unop
  have hi : CommRingCat.ofHom (algebraMap R B) ≫ i.hom = CommRingCat.ofHom (algebraMap R A) := by
    change CommRingCat.ofHom _ ≫ Spec.preimage u.hom.left = _
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage]
    exact congrArg (fun h => h.left) hu
  let f : B ≃ₐ[R] A := AlgEquiv.ofRingEquiv (f := i.commRingCatIsoToRingEquiv)
    (fun r => RingHom.congr_fun (congrArg CommRingCat.Hom.hom hi) r)
  exact ⟨f.symm⟩

private def totalPoints : Points R B ≃ₜ ptFunctor.obj (total R B) :=
  letI := Algebra.compHom B (algebraMap ℂ R)
  affPtHomeomorph B

end

variable {R X : Type} [CommRing R] [Algebra ℂ R] [TopologicalSpace X]
  (e : X ≃ₜ AffPt R)

private def basePoints : X ≃ₜ ptFunctor.obj (base R) := e.trans (affPtHomeomorph R)

private theorem projection_apply (B : Type) [CommRing B] [Algebra R B] (a : Points R B) :
    ptFunctor.map (projection R B) (totalPoints R B a) = basePoints e (proj e B a) := by
  let := Algebra.compHom B (algebraMap ℂ R)
  let : IsScalarTower ℂ R B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let φ := IsScalarTower.toAlgHom ℂ R B
  change ptFunctor.map (projection R B) (affPtHomeomorph B a) =
    affPtHomeomorph R (e (e.symm (AffPt.comap φ a)))
  rw [e.apply_symm_apply, affPtHomeomorph_apply, affPtHomeomorph_apply, affPtEquiv_comap]
  rfl

private theorem transferCover (B : Type) [CommRing B] [Algebra R B]
    (hc : IsCoveringMap (ptFunctor.map (projection R B)))
    (hf : ∀ x : ptFunctor.obj (base R), ((ptFunctor.map (projection R B)) ⁻¹' {x}).Finite) :
    IsCoveringMap (proj e B) ∧ ∀ x : X, ((proj e B) ⁻¹' {x}).Finite := by
  constructor
  · have he : (basePoints e).symm ∘ ptFunctor.map (projection R B) ∘ totalPoints R B =
        proj e B := by
      funext a
      rw [Function.comp_apply, Function.comp_apply, projection_apply e, Homeomorph.symm_apply_apply]
    rw [← he]
    exact (hc.comp_homeomorph (totalPoints R B)).homeomorph_comp (basePoints e).symm
  · intro x
    apply ((hf (basePoints e x)).preimage (totalPoints R B).injective.injOn).subset
    intro a ha
    change proj e B a = x at ha
    change ptFunctor.map (projection R B) (totalPoints R B a) = basePoints e x
    rw [projection_apply e, ha]

private theorem transferIso {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (σ : Points R A ≃ₜ Points R B) (hσ : proj e B ∘ σ = proj e A) :
    ∃ τ : ptFunctor.obj (total R A) ≃ₜ ptFunctor.obj (total R B),
      ∀ a, ptFunctor.map (projection R B) (τ a) = ptFunctor.map (projection R A) a := by
  refine ⟨(totalPoints R A).symm.trans (σ.trans (totalPoints R B)), ?_⟩
  intro a
  obtain ⟨a, rfl⟩ := (totalPoints R A).surjective a
  rw [Homeomorph.trans_apply, Homeomorph.symm_apply_apply, Homeomorph.trans_apply,
    projection_apply e, projection_apply e]
  exact congrArg (basePoints e) (congrFun hσ a)

/-- The complex point space of every finite type complex algebra is locally path connected. -/
theorem localPath (R : Type) [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] :
    LocallyPathConnectedSpace (AffPt R) := by
  have := StableAdams.ConnectiveComplexKTheory.SingularLocal.slc_AffPt R
  infer_instance

variable [Algebra.FiniteType ℂ R]

/-- Finite étale algebras give covering maps with finite, possibly empty fibres. -/
theorem covering (B : Type) [CommRing B] [Algebra R B] [Module.Finite R B] [Algebra.Etale R B] :
    IsCoveringMap (proj e B) ∧ ∀ x : X, ((proj e B) ⁻¹' {x}).Finite := by
  have : IsAffine (base R).left := inferInstanceAs (IsAffine (Spec (.of R)))
  have := baseFiniteType R
  have := projectionFinite R B
  have := projectionEtale R B
  obtain ⟨hc, hf⟩ := StableAdams.EtaleHomotopyType.Artin.finite_etale_isCoveringMap
    (base R) (total R B) (projection R B)
  exact transferCover e B hc hf

/-- A homeomorphism of point spaces over the base yields an isomorphism of R-algebras. -/
theorem reflectIso (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Module.Finite R A] [Module.Finite R B] [Algebra.Etale R A] [Algebra.Etale R B]
    (σ : Points R A ≃ₜ Points R B) (hσ : proj e B ∘ σ = proj e A) :
    Nonempty (A ≃ₐ[R] B) := by
  have : IsAffine (base R).left := inferInstanceAs (IsAffine (Spec (.of R)))
  have := baseFiniteType R
  have := projectionFinite R A
  have := projectionFinite R B
  have := projectionEtale R A
  have := projectionEtale R B
  obtain ⟨τ, hτ⟩ := transferIso e σ hσ
  obtain ⟨u, ⟨hu, _⟩, _⟩ := StableAdams.EtaleHomotopyType.Artin.existsUnique_iso_of_homeomorph
    (projection R A) (projection R B) τ hτ
  exact algIso R A B u hu

end RPH.Splitting.Complex
