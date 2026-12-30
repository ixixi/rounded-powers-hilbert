module

public import RPH.LogUniform

@[expose] public section


/-! Glue local effective Cartier equations using the kernels of the
closed subschemes that they define on the affine opens. -/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
namespace RPH.LogForm
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {X Y : Scheme.{0}}

set_option maxHeartbeats 500000 in
theorem principal_kernel [IsLocallyNoetherian X] (U : X.affineOpens) (s : Γ(X,U.1)) :
    ∃ (Y : Scheme.{0}) (f : Y ⟶ X), QuasiCompact f ∧
      (∀ x : Y, f x ∈ U.1) ∧ f.ker.ideal U = Ideal.span {s} := by
  let I := Ideal.span {s}
  let B := CommRingCat.of (Γ(X,U.1) ⧸ I)
  let p : Γ(X,U.1) ⟶ B := CommRingCat.ofHom (Ideal.Quotient.mk I)
  let g := Spec.map p
  let f := g ≫ U.2.fromSpec
  have := IsLocallyNoetherian.component_noetherian U
  have : IsNoetherianRing B := inferInstanceAs (IsNoetherianRing (Γ(X,U.1) ⧸ I))
  have : QuasiCompact f := quasiCompact_of_noetherianSpace_source f
  refine ⟨Spec B,f,this,fun x => ?_,?_⟩
  · change g x ∈ U.2.fromSpec ⁻¹ᵁ U.1
    rw [U.2.fromSpec_preimage_self]
    trivial
  let h := (eqToHom U.2.fromSpec_preimage_self).op
  have eq : f.app U.1 = p ≫ (Scheme.ΓSpecIso B).inv ≫
      (Spec B).presheaf.map ((TopologicalSpace.Opens.map g.base).map h.unop).op := by
    unfold f
    rw [Scheme.Hom.comp_app,U.2.fromSpec_app_self,Category.assoc,g.naturality,
      ← Category.assoc,← Category.assoc p,Scheme.ΓSpecIso_inv_naturality]
    rfl
  have hi := (ConcreteCategory.bijective_of_isIso ((Spec B).presheaf.map
    ((TopologicalSpace.Opens.map g.base).map h.unop).op)).1
  have hj := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso B).inv).1
  rw [Scheme.Hom.ker_apply,eq]
  ext a
  rw [RingHom.mem_ker]
  erw [ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,
    map_eq_zero_iff _ hi,
    map_eq_zero_iff _ hj]
  exact Ideal.Quotient.eq_zero_iff_mem

theorem kernel_of_stalks (f : Y ⟶ X) [QuasiCompact f]
    (U V : X.affineOpens) (s : Γ(X,U.1)) (t : Γ(X,V.1))
    (hU : ∀ y : Y, f y ∈ U.1) (hs : s ∈ f.ker.ideal U)
    (h : ∀ z (hz : z ∈ U.1) (hz' : z ∈ V.1),
      X.presheaf.germ U.1 z hz s ∣ X.presheaf.germ V.1 z hz' t) : t ∈ f.ker.ideal V := by
  rw [Scheme.Hom.ker_apply,RingHom.mem_ker] at hs ⊢
  apply TopCat.Presheaf.section_ext Y.sheaf
  intro y hy
  have he : f.stalkMap y (X.presheaf.germ U.1 (f y) (hU y) s) = 0 := by
    rw [f.germ_stalkMap_apply]
    exact (congrArg (Y.presheaf.germ _ _ _) hs).trans (map_zero _)
  have hm := map_dvd (f.stalkMap y).hom (h (f y) (hU y) hy)
  have hm' := zero_dvd_iff.mp (he ▸ hm)
  exact (f.germ_stalkMap_apply V.1 y hy t).symm.trans (hm'.trans (map_zero (Y.presheaf.germ _ _ hy).hom).symm)

end RPH.LogForm
