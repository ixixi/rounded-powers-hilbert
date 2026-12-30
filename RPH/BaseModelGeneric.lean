module

public import RPH.BaseModelGraphClosure
public import RPH.LogNormalize
public import RPH.LogLaurent
public import Mathlib.AlgebraicGeometry.SpreadingOut

@[expose] public section


/-! A dominant field point evaluates the generic stalk in its field.
On normalizing in an algebraic extension, that evaluation is bijective. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.Projection RPH.GenericLaurent RPH.Laurent RPH.Series RPH.LogForm RPH.ModelHeight.Fibre
open scoped Classical
namespace RPH.ModelHeight.Graph
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

variable {Ω : Type} [Field Ω] {X Y : Scheme.{0}}

theorem generic [AlgebraicGeometry.IsIntegral X] (p : sp Ω ⟶ X) [IsDominant p] :
    supp p = genericPoint X := by
  have h := (genericPoint_spec (sp Ω)).image p.continuous
  rw [Set.image_univ,p.denseRange.closure_range] at h
  exact (congrArg p (Subsingleton.elim _ _)).trans (h.eq (genericPoint_spec _))

theorem eval_injective [AlgebraicGeometry.IsIntegral X] (p : sp Ω ⟶ X) [IsDominant p] :
    Function.Injective (evalAt p) := by
  suffices aux : ∀ x : X, x = genericPoint X → ∀ g : O x →+* Ω, Function.Injective g from
    aux _ (generic p) _
  rintro _ rfl g
  let _ : Field (O (genericPoint X)) := inferInstanceAs (Field X.functionField)
  exact g.injective

theorem field_scalar (U : (sp Ω).Opens) (h : supp (𝟙 (sp Ω)) ∈ U) :
    Function.Bijective (scalar (evalAt (𝟙 (sp Ω))) U h) := by
  have he : U = ⊤ := eq_top_iff.mpr (fun z _ =>
    (Subsingleton.elim z (supp (𝟙 (sp Ω)))).symm ▸ h)
  subst U
  have hr := Scheme.germ_stalkClosedPointTo_Spec (𝟙 (CommRingCat.of Ω))
  rw [Spec.map_id,Category.comp_id] at hr
  change Function.Bijective
    ((sp Ω).presheaf.germ ⊤ _ h ≫ Scheme.stalkClosedPointTo (𝟙 (sp Ω))).hom
  rw [hr]
  exact ConcreteCategory.bijective_of_isIso _

theorem eval_section (p : sp Ω ⟶ X) (U : X.Opens) (h : supp p ∈ U) (r : Γ(X,U)) :
    scalar (evalAt (𝟙 (sp Ω))) (p ⁻¹ᵁ U) h (p.app U r) =
    scalar (evalAt p) U h r := by
  have hi : supp (𝟙 (sp Ω) ≫ p) ∈ U := by rwa [Category.id_comp]
  exact (eval_proj (𝟙 (sp Ω)) p U hi r).trans (eval_same_point (Category.id_comp _) hi h r)

theorem eval_restrict (p : sp Ω ⟶ X) (U : X.Opens) (W : (sp Ω).Opens)
    (e : W ≤ p ⁻¹ᵁ U) (h : supp (𝟙 (sp Ω)) ∈ W) (r : Γ(X,U)) :
    scalar (evalAt (𝟙 (sp Ω))) W h (p.appLE U W e r) = scalar (evalAt p) U (e h) r := by
  change evalAt _ ((sp Ω).presheaf.germ W _ h
    ((sp Ω).presheaf.map (homOfLE e).op (p.app U r))) = _
  rw [TopCat.Presheaf.germ_res_apply]
  exact eval_section p U (e h) r

theorem integral_mem (p : sp Ω ⟶ X) (U : X.Opens) (ha : IsAffineOpen U)
    (h : supp p ∈ U) :
    let _ := (scalar (evalAt p) U h).toAlgebra
    ∀ z : Ω, _root_.IsIntegral Γ(X,U) z → z ∈ (evalAt p.toNormalization).range := by
  intro _ z hz
  let W := p ⁻¹ᵁ U
  let _ := (p.app U).hom.toAlgebra
  let e : Γ(sp Ω,W) ≃ₐ[Γ(X,U)] Ω :=
    AlgEquiv.ofBijective
      { scalar (evalAt (𝟙 (sp Ω))) W h with commutes' := eval_section p U h }
      (field_scalar W h)
  let a : integralClosure Γ(X,U) Γ(sp Ω,W) := ⟨e.symm z,hz.map e.symm⟩
  let V := p.fromNormalization ⁻¹ᵁ U
  let r := (p.normalizationObjIso ha).inv a
  have hw : W ≤ p.toNormalization ⁻¹ᵁ V := by
    unfold W V
    rw [← Scheme.Hom.comp_preimage,Scheme.Hom.toNormalization_fromNormalization]
  have he : p.toNormalization.appLE V W hw r = a.val := by
    have he := (p.normalizationObjIso_hom_val ha).symm
    rw [← Iso.inv_comp_eq] at he
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) a
  refine ⟨p.normalization.presheaf.germ V _ (hw h) r,?_⟩
  change scalar (evalAt p.toNormalization) V (hw h) r = z
  rw [← eval_restrict p.toNormalization V W hw h,he]
  exact e.apply_symm_apply z

theorem quotient_mem [AlgebraicGeometry.IsIntegral X] (p : sp Ω ⟶ X) [IsDominant p]
    (a b : Ω) (ha : a ∈ (evalAt p).range) (hb : b ∈ (evalAt p).range) :
    a / b ∈ (evalAt p).range := by
  suffices aux : ∀ x : X, x = genericPoint X → ∀ g : O x →+* Ω,
      a ∈ g.range → b ∈ g.range → a / b ∈ g.range from aux _ (generic p) _ ha hb
  rintro _ rfl g ⟨r,rfl⟩ ⟨s,rfl⟩
  let _ : Field (O (genericPoint X)) := inferInstanceAs (Field X.functionField)
  exact ⟨r/s,map_div₀ _ _ _⟩

theorem normalization_eval [AlgebraicGeometry.IsIntegral X] (p : sp Ω ⟶ X) [IsDominant p]
    (U : X.Opens) (ha : IsAffineOpen U) (h : supp p ∈ U)
    (halg : let _ := (scalar (evalAt p) U h).toAlgebra
            Algebra.IsAlgebraic Γ(X,U) Ω) :
    Function.Bijective (evalAt p.toNormalization) := by
  let _ := (scalar (evalAt p) U h).toAlgebra
  have hi : Function.Injective (algebraMap Γ(X,U) Ω) :=
    (eval_injective p).comp (germ_injective_of_isIntegral X _ h)
  have : Algebra.IsAlgebraic Γ(X,U) Ω := halg
  have : IsFractionRing (integralClosure Γ(X,U) Ω) Ω :=
    integralClosure.isFractionRing_of_algebraic (fun x hx => hi (hx.trans (map_zero _).symm))
  refine ⟨eval_injective _,fun z => ?_⟩
  obtain ⟨a,b,_,he⟩ := IsFractionRing.div_surjective (integralClosure Γ(X,U) Ω) z
  rw [← he]
  exact quotient_mem _ _ _ (integral_mem p U ha h a.val a.property)
    (integral_mem p U ha h b.val b.property)

end RPH.ModelHeight.Graph
