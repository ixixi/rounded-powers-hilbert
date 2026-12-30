module

public import RPH.BaseModel
public import RPH.LogSmooth
public import Mathlib.AlgebraicGeometry.Normalization

@[expose] public section


/-! The smooth model factors through the normalization of a target
in the given covering field. We first normalize the smooth source
in its own field and check the isomorphism on affine opens. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.Projection RPH.GenericLaurent RPH.Laurent RPH.Series RPH.LogForm RPH.ModelHeight.Fibre
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral Cover.op
attribute [local instance] Cover.proper Cover.sm

variable {K E Ω I : Type} [Field K] [NumberField K] [Field E] [Field Ω]

theorem normal_bijective {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra R Ω] [IsFractionRing R Ω] [IsIntegrallyClosed R]
    (t : S →+* Ω) (ht : Function.Injective t)
    (he : ∀ r, t (algebraMap R S r) = algebraMap R Ω r) :
    Function.Bijective (algebraMap R (integralClosure R S)) := by
  let g : S →ₐ[R] Ω := { t with commutes' := he }
  constructor
  · intro x y h
    apply IsFractionRing.injective R Ω
    rw [← he,← he]
    exact congrArg t (congrArg Subtype.val h)
  · intro x
    obtain ⟨r,hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
      ((show _root_.IsIntegral R x.val from x.property).map g)
    exact ⟨r,Subtype.ext (ht ((he r).trans hr))⟩

variable {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω}
    (V : Cover f P ρ η)

namespace Cover

theorem normalization_app (hreg : RegularFactorial) (U : V.X.Opens)
    (ha : IsAffineOpen U) [Nonempty U] :
    IsIso (V.fieldPoint.fromNormalization.app U) := by
  obtain ⟨σ,hσ⟩ := field_identification V
  have h : supp V.fieldPoint ∈ U := by
    rw [show supp V.fieldPoint = genericPoint V.X from Dimension.chart_generic V.i V.ι V.inj]
    exact ((genericPoint_spec V.X).mem_open_set_iff U.isOpen).mpr
      (by simpa using (inferInstance : Nonempty U))
  let _ := (V.fieldPoint.app U).hom.toAlgebra
  let _ := (inField σ U).toAlgebra
  have := fraction_affine σ ha
  have := normal_open V hreg U ha inferInstance
  let e := (sp Ω).presheaf.mapIso
    (eqToIso (Scheme.preimage_eq_top_of_closedPoint_mem V.fieldPoint h).symm).op ≪≫
    Scheme.ΓSpecIso (.of Ω)
  have ht : Function.Injective e.hom.hom := (ConcreteCategory.bijective_of_isIso e.hom).1
  have he (r : Γ(V.X,U)) : e.hom.hom (V.fieldPoint.app U r) = inField σ U r := by
    have hz := Scheme.germ_stalkClosedPointTo V.fieldPoint U h
    exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hz.symm) r).trans (hσ U h r).symm
  rw [Scheme.Hom.fromNormalization_app _ ha]
  have : IsIso (CommRingCat.ofHom (algebraMap Γ(V.X,U)
      (integralClosure Γ(V.X,U) Γ(sp Ω,V.fieldPoint ⁻¹ᵁ U)))) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (normal_bijective e.hom.hom ht he)
  infer_instance

theorem normalization_iso (hreg : RegularFactorial) :
    IsIso V.fieldPoint.fromNormalization := by
  rw [← MorphismProperty.isomorphisms.iff,
    IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := .isomorphisms _) _ (iSup_affineOpens_eq_top V.X)]
  intro U
  rw [MorphismProperty.isomorphisms.iff,
    isIso_morphismRestrict_iff_isIso_app V.fieldPoint.fromNormalization U.2]
  by_cases h : Nonempty U.1
  · exact V.normalization_app hreg _ U.2
  have he : U.1 = ⊥ := le_bot_iff.mp (fun x hx => (h ⟨x,hx⟩).elim)
  rw [he,ConcreteCategory.isIso_iff_bijective]
  refine ⟨fun _ _ _ => Subsingleton.elim _ _,fun y => ⟨0,?_⟩⟩
  have : Subsingleton Γ(V.fieldPoint.normalization,V.fieldPoint.fromNormalization ⁻¹ᵁ ⊥) := by
    rw [Scheme.Hom.preimage_bot]
    infer_instance
  exact Subsingleton.elim _ _

/-- The projection to an arbitrary target lifts to the normalization
in Ω. Both the factorization and its generic restriction are specified. -/
theorem factor_normalization (hreg : RegularFactorial) {Z : Scheme.{0}} (p : V.X ⟶ Z) :
    let f := V.fieldPoint ≫ p
    ∃ b : V.X ⟶ f.normalization, b ≫ f.fromNormalization = p ∧
      V.fieldPoint ≫ b = f.toNormalization ∧ IsDominant b := by
  intro f
  let t := pullback.fst p f.fromNormalization
  let s := pullback.snd p f.fromNormalization
  let i := pullback.lift V.fieldPoint f.toNormalization
    (show V.fieldPoint ≫ p = f.toNormalization ≫ f.fromNormalization from
      f.toNormalization_fromNormalization.symm)
  have hi : V.fieldPoint = i ≫ t := (pullback.lift_fst ..).symm
  have := V.normalization_iso hreg
  let b := inv V.fieldPoint.fromNormalization ≫ V.fieldPoint.normalizationDesc i t hi
  have hb : b ≫ t = 𝟙 V.X := by
    rw [show b = _ from rfl,Category.assoc,Scheme.Hom.normalizationDesc_comp,IsIso.inv_hom_id]
  have he : V.fieldPoint ≫ b = i := by
    have eq : V.fieldPoint ≫ inv V.fieldPoint.fromNormalization = V.fieldPoint.toNormalization := by
      rw [IsIso.comp_inv_eq,Scheme.Hom.toNormalization_fromNormalization]
    rw [show b = _ from rfl,← Category.assoc,eq,Scheme.Hom.toNormalization_normalizationDesc]
  have hp : V.fieldPoint ≫ b ≫ s = f.toNormalization := by
    rw [← Category.assoc,he]
    exact pullback.lift_snd ..
  refine ⟨b ≫ s,?_,hp,?_⟩
  · rw [Category.assoc,show s ≫ f.fromNormalization = t ≫ p from pullback.condition.symm,
      ← Category.assoc,hb,Category.id_comp]
  · have : IsDominant (V.fieldPoint ≫ b ≫ s) := by rw [hp]; infer_instance
    exact IsDominant.of_comp V.fieldPoint _

end Cover
end RPH.ModelHeight
