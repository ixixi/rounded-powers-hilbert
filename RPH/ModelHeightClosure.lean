module

public import RPH.ModelHeightCriterion
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion

@[expose] public section


/-! Projective closures of an affine model and finitely many maps. The
extensions of the maps are constructed by successive projective graphs. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Vojta
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K R I J : Type} [Field K] [CharZero K] [CommRing R] [IsDomain R] [Algebra K R]
    {X Y : Scheme.{0}} [Finite J]

abbrev projectiveSpace (J : Type) := Proj (MvPolynomial.homogeneousSubmodule J ℤ)

theorem image_integral (j : X ⟶ Y) [QuasiCompact j] [AlgebraicGeometry.IsIntegral X] :
    AlgebraicGeometry.IsIntegral j.image := by
  have := to_image j
  have := IsSchemeTheoreticallyDominant.isReduced j.toImage
  have : IrreducibleSpace j.image := by
    rw [irreducibleSpace_def]
    change IsIrreducible Set.univ
    rw [← denseRange_iff_closure_range.mp j.toImage.denseRange]
    apply IsIrreducible.closure
    simpa using (IrreducibleSpace.isIrreducible_univ X).image j.toImage
      j.toImage.continuous.continuousOn
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem image_projective (f : X ⟶ Y ⨯ projectiveSpace J) :
    OAI.NumberTheory.Vojta.Projective (f.imageι ≫ prod.fst) := by
  refine ⟨J,inferInstance,f.imageι ≫ prod.snd,?_⟩
  rw [show prod.lift (f.imageι ≫ prod.fst) (f.imageι ≫ prod.snd) = f.imageι from
    prod.hom_ext (prod.lift_fst _ _) (prod.lift_snd _ _)]
  infer_instance

omit [Finite J] in
theorem separated_proj (X : Scheme.{0}) (J : Type) :
    IsSeparated (prod.fst : X ⨯ projectiveSpace J ⟶ X) := by
  rw [← prodIsoPullback_hom_fst]
  infer_instance

omit [CharZero K] in
theorem compactify (t : sp R ⟶ projectiveSpace J)
    (ht : IsImmersion (prod.lift (spMap (algebraMap K R)) t)) :
    ∃ (X : Scheme.{0}) (π : X ⟶ sp K) (i : sp R ⟶ X),
      AlgebraicGeometry.IsIntegral X ∧ OAI.NumberTheory.Vojta.Projective π ∧
      IsOpenImmersion i ∧ i ≫ π = spMap (algebraMap K R) := by
  let f := prod.lift (spMap (algebraMap K R)) t
  have : IsImmersion f := ht
  have := separated_proj (sp K) J
  have : QuasiCompact (f ≫ prod.fst) := by rw [show f = prod.lift _ _ from rfl,prod.lift_fst]; infer_instance
  have : QuasiCompact f := QuasiCompact.of_comp f prod.fst
  refine ⟨_,_,f.toImage,image_integral f,image_projective f,inferInstance,?_⟩
  rw [Scheme.Hom.toImage_imageι_assoc,show f = prod.lift _ _ from rfl,prod.lift_fst]

variable (π : X ⟶ sp K) (hp : OAI.NumberTheory.Vojta.Projective π)
    (i : sp R ⟶ X) [IsOpenImmersion i] (hi : i ≫ π = spMap (algebraMap K R))

include hp hi in
theorem add_graph (setup : Setup) (t : sp R ⟶ projectiveSpace J) :
    ∃ (Y : Scheme.{0}) (g : Y ⟶ X) (k : sp R ⟶ Y) (q : Y ⟶ projectiveSpace J),
      AlgebraicGeometry.IsIntegral Y ∧ OAI.NumberTheory.Vojta.Projective (g ≫ π) ∧
      IsOpenImmersion k ∧ k ≫ g = i ∧ k ≫ q = t := by
  have := (setup.projective π hp).proper
  let f := prod.lift i t
  have hf : f ≫ prod.fst = i := prod.lift_fst _ _
  have : QuasiCompact (f ≫ prod.fst ≫ π) := by
    rw [← Category.assoc,hf,hi]
    infer_instance
  have := separated_proj X J
  have : QuasiCompact f := QuasiCompact.of_comp f (prod.fst ≫ π)
  have : IsImmersion (f ≫ prod.fst) := by rw [hf]; infer_instance
  have : IsImmersion f := IsImmersion.of_comp f prod.fst
  refine ⟨_,f.imageι ≫ prod.fst,f.toImage,f.imageι ≫ prod.snd,image_integral f,
    ((setup.projective π hp).relative _).mp (image_projective f),inferInstance,?_,?_⟩
  · rw [Scheme.Hom.toImage_imageι_assoc,hf]
  · rw [Scheme.Hom.toImage_imageι_assoc]
    exact prod.lift_snd _ _

include hp hi in
theorem add_graphs [AlgebraicGeometry.IsIntegral X] (setup : Setup)
    (t : I → (sp R ⟶ projectiveSpace J)) (s : Finset I) :
    ∃ (Y : Scheme.{0}) (π' : Y ⟶ sp K) (k : sp R ⟶ Y),
      AlgebraicGeometry.IsIntegral Y ∧ OAI.NumberTheory.Vojta.Projective π' ∧
      IsOpenImmersion k ∧ k ≫ π' = spMap (algebraMap K R) ∧
      ∀ b ∈ s, ∃ q : Y ⟶ projectiveSpace J, k ≫ q = t b := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_,π,i,inferInstance,hp,inferInstance,hi,by simp⟩
  | @insert b s hb ih =>
    obtain ⟨Z,σ,u,hZ,hσ,hu,he,hq⟩ := ih
    obtain ⟨Y,g,k,r,hY,hg,hk,hk',hr⟩ := add_graph σ hσ u he setup (t b)
    refine ⟨Y,g ≫ σ,k,hY,hg,hk,by rw [← Category.assoc,hk',he],?_⟩
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|ha'
    · exact ⟨r,hr⟩
    · obtain ⟨q,h⟩ := hq a ha'
      exact ⟨g ≫ q,by rw [← Category.assoc,hk',h]⟩

end RPH.ModelHeight
