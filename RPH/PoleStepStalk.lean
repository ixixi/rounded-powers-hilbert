module

public import RPH.PoleStepIdeal

@[expose] public section


/-! The pole ideal on the variety is the restriction of the pole ideal on
each arithmetic model carrying the point of the function field. -/
noncomputable section
open Filter Topology NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.ModelHeight RPH.ModelHeight.Fibre RPH.Projection RPH.Laurent RPH.LogForm
open RPH.DivisorOrder RPH.Series
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

namespace Pole
theorem stalk {Y : Scheme.{0}} {Ω : Type} [Field Ω] (p : sp Ω ⟶ Y) (η : Ω)
    (y : Y) (g : O y →+* Ω)
    (h : ∀ (U : Y.Opens) (_ : y ∈ U), supp p ∈ U)
    (hg : ∀ (U : Y.Opens) (hy : y ∈ U) (r : Γ(Y,U)),
      g (Y.presheaf.germ U y hy r) = scalar (evalAt p) U (h U hy) r) :
    idealAt (sheaf p η) y = den g η := by
  obtain ⟨U,ha,hy,_⟩ := exists_isAffineOpen_mem_and_subset (X := Y)
    (U := ⊤) (x := y) trivial
  let z : U := ⟨y,hy⟩
  let _ := Y.presheaf.algebra_section_stalk z
  have := ha.isLocalization_stalk z
  have he : (sheaf p η).ideal ⟨U,ha⟩ = den (g.comp (Y.presheaf.germ U y hy).hom) η := by
    change (if e : supp p ∈ U then den (scalar (evalAt p) U e) η else ⊤) = _
    rw [dite_eq_left (h U hy)]
    exact congrArg (fun f => den f η) (RingHom.ext (fun r => (hg U hy r).symm))
  rw [ideal_on_affine _ ⟨U,ha⟩ hy,he]
  exact map_den (ha.primeIdealOf z).asIdeal.primeCompl g η

attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper Family.ft
variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    {σ : V.X.functionField ≃+* Ω}

theorem generic_stalk (hσ : Compatible V σ) (x : V.X) :
    idealAt (sheaf V.fieldPoint η) x = den (fromStalk σ x) η := by
  refine stalk _ _ _ _ ?_ ?_
  · intro U hx
    have : Nonempty U := ⟨⟨x,hx⟩⟩
    exact Cover.field_mem U
  intro U hx r
  have : Nonempty U := ⟨⟨x,hx⟩⟩
  exact (fromStalk_germ σ hx r).trans (hσ _ _ _)

theorem model_stalk (hσ : Compatible V σ) (N : Arithmetic V.π) (x : V.X) :
    idealAt (sheaf (V.fieldPoint ≫ N.j) η) (N.j x) =
      den ((fromStalk σ x).comp (N.j.stalkMap x).hom) η := by
  refine stalk _ _ _ _ ?_ ?_
  · intro U hx
    have : Nonempty (N.j ⁻¹ᵁ U) := ⟨⟨x,hx⟩⟩
    exact Cover.field_mem (N.j ⁻¹ᵁ U)
  intro U hx r
  have : Nonempty (N.j ⁻¹ᵁ U) := ⟨⟨x,hx⟩⟩
  change fromStalk σ x (N.j.stalkMap x (N.Y.presheaf.germ U _ hx r)) =
    Scheme.stalkClosedPointTo (V.fieldPoint ≫ N.j) _
  rw [N.j.germ_stalkMap_apply,fromStalk_germ σ (U := N.j ⁻¹ᵁ U) (y := x) hx,
    Scheme.stalkClosedPointTo_comp]
  change _ = evalAt V.fieldPoint (N.j.stalkMap (supp V.fieldPoint)
    (N.Y.presheaf.germ U _ (Cover.field_mem (N.j ⁻¹ᵁ U)) r))
  exact (hσ _ (Cover.field_mem (N.j ⁻¹ᵁ U)) (N.j.app U r)).trans (congrArg (evalAt V.fieldPoint)
    (N.j.germ_stalkMap_apply U (supp V.fieldPoint) (Cover.field_mem (N.j ⁻¹ᵁ U)) r).symm)

theorem model_bijective {X : Scheme.{0}} {π : X ⟶ sp K} (N : Arithmetic π) (x : X) :
    Function.Bijective (N.j.stalkMap x).hom := by
  have := N.preimmersion
  obtain ⟨hf,_,_⟩ := integers_generic K
  have : Flat N.j := by rw [← N.genericFibre.isoPullback_hom_fst]; infer_instance
  refine ⟨?_,N.j.stalkMap_surjective x⟩
  let _ := (N.j.stalkMap x).hom.toAlgebra
  have : (N.j.stalkMap x).hom.FaithfullyFlat :=
    @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
      (Flat.stalkMap N.j x) (N.j.toLRSHom.prop x)
  exact this.injective

theorem restriction (hσ : Compatible V σ) (N : Arithmetic V.π) :
    sheaf V.fieldPoint η = (sheaf (V.fieldPoint ≫ N.j) η).comap N.j := by
  obtain ⟨_,_,hc⟩ := integers_generic K
  have : QuasiCompact N.j := by rw [← N.genericFibre.isoPullback_hom_fst]; infer_instance
  refine BaseDivisor.comap_of_stalks N.j _ _ fun x => ?_
  rw [generic_stalk hσ,model_stalk hσ]
  have hs := (model_bijective N x).surjective
  apply Eq.symm
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_) ?_
  · rintro a ⟨b,hb⟩
    exact ⟨N.j.stalkMap x b,hb⟩
  rintro a ⟨b,hb⟩
  obtain ⟨r,rfl⟩ := hs a
  obtain ⟨s,rfl⟩ := hs b
  exact Ideal.mem_map_of_mem _ (show r ∈ den _ η from ⟨s,hb⟩)

end Pole
end RPH.ModelHeight
