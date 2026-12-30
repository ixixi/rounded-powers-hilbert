module

public import RPH.HeightBigFibre

@[expose] public section


/-! A section divided by a frame is regular. We glue the ratios in the
structure sheaf and then evaluate them at arbitrary field-valued points. -/
noncomputable section
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open TopologicalSpace Opposite
open scoped Classical
namespace RPH.ModelHeight.Fibre
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {X : Scheme.{0}} {H : X.Modules} {U V : X.Opens}

theorem scalar_unique (b : StalkCoordinates H) (t : Γ(H,U)) (x : X) (h : x ∈ U)
    (ht : Generates H t x h) : Function.Injective (fun r : O x => r • germ H t x h) := by
  have hc : (b x).symm 1 ∈ Submodule.span (O x) {germ H t x h} := by
    rw [ht]
    exact Submodule.mem_top
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hc
  intro r s e
  have hr := congrArg (c • ·) e
  change c • (r • germ H t x h) = c • (s • germ H t x h) at hr
  rw [smul_comm c r,smul_comm c s,hc] at hr
  simpa only [map_smul,LinearEquiv.apply_symm_apply,smul_eq_mul,mul_one] using congrArg (b x) hr

theorem local_ratio (t : Γ(H,U)) (s : Γ(H,⊤)) (x : X) (h : x ∈ U)
    (ht : Generates H t x h) :
    ∃ (W : X.Opens) (_ : x ∈ W) (i : W ⟶ U) (r : Γ(X,W)),
      ∀ y (hy : y ∈ W), X.presheaf.germ W y hy r • germ H t y (i.le hy) =
        germ H s y trivial := by
  have hs : germ H s x trivial ∈ Submodule.span (O x) {germ H t x h} := by
    rw [ht]
    exact Submodule.mem_top
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hs
  obtain ⟨Z,hZU,hZ,g,rfl⟩ := X.presheaf.exists_le_germ_eq c h
  let i : Z ⟶ U := homOfLE hZU
  let v : Γ(H,Z) := H.presheaf.map i.op t
  have he : germ H (g • v) x hZ = germ H s x trivial := by
    exact ((presheaf H).germ_smul x Z hZ g v).trans
      ((congrArg (X.presheaf.germ Z x hZ g • ·)
        (H.presheaf.germ_res_apply i x hZ t)).trans hc)
  obtain ⟨W,hW,j,k,hjk⟩ := H.presheaf.germ_eq (V := ⊤) x hZ trivial _ _ he
  refine ⟨W,hW,j ≫ i,X.presheaf.map j.op g,?_⟩
  intro y hy
  have e := congrArg (H.presheaf.germ W y hy) hjk
  erw [H.presheaf.germ_res_apply,H.presheaf.germ_res_apply] at e
  rw [X.presheaf.germ_res_apply]
  exact (congrArg (X.presheaf.germ Z y (j.le hy) g • ·)
    (H.presheaf.germ_res_apply i y (j.le hy) t).symm).trans
    (((presheaf H).germ_smul y Z (j.le hy) g v).symm.trans e)

theorem regular_ratio (b : StalkCoordinates H) (t : Γ(H,U))
    (ht : ∀ x hx, Generates H t x hx) (s : Γ(H,⊤)) :
    ∃ r : Γ(X,U), ∀ x (h : x ∈ U),
      X.presheaf.germ U x h r • germ H t x h = germ H s x trivial := by
  choose W hW i r hr using fun x : U => local_ratio t s x.val x.property (ht _ _)
  have hcover : U ≤ iSup W := by
    intro x hx
    exact Opens.mem_iSup.mpr ⟨⟨x,hx⟩,hW ⟨x,hx⟩⟩
  have hc : TopCat.Presheaf.IsCompatible X.presheaf W r := by
    intro x y
    apply TopCat.Presheaf.section_ext X.sheaf
    intro z hz
    erw [X.presheaf.germ_res_apply,X.presheaf.germ_res_apply]
    exact scalar_unique b t z ((i x).le hz.1) (ht _ _)
      ((hr x z hz.1).trans (hr y z hz.2).symm)
  obtain ⟨g,hg,_⟩ := TopCat.Sheaf.existsUnique_gluing' X.sheaf W U i hcover r hc
  refine ⟨g,?_⟩
  intro x hx
  let z : U := ⟨x,hx⟩
  erw [← X.presheaf.germ_res_apply (i z) x (hW z),hg]
  exact hr z _ (hW z)


variable {R F : Type} [CommRing R] [Field F]
    (i : sp R ⟶ X) (hi : ∀ x, i x ∈ U)

def restrictToAffine (r : Γ(X,U)) : R :=
  (i.appLE U ⊤ (fun x _ => hi x) ≫ (Scheme.ΓSpecIso (.of R)).hom) r

theorem restrictToAffine_eval (p : R →+* F) (r : Γ(X,U)) :
    Scheme.stalkClosedPointTo (spMap p ≫ i)
      (X.presheaf.germ U _ (hi (supp (spMap p))) r) =
      p (restrictToAffine i hi r) := by
  have h : X.presheaf.germ U _ (hi (supp (spMap p))) ≫
      Scheme.stalkClosedPointTo (spMap p ≫ i) =
      i.appLE U ⊤ (fun x _ => hi x) ≫ (Scheme.ΓSpecIso (.of R)).hom ≫
        CommRingCat.ofHom p := by
    rw [Scheme.stalkClosedPointTo_comp]
    erw [Scheme.Hom.germ_stalkMap_assoc,← Scheme.germ_stalkClosedPointTo_Spec,
      Scheme.Hom.appLE,Category.assoc,TopCat.Presheaf.germ_res_assoc]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) r

theorem ratio_on_affine (b : StalkCoordinates H) (t : Γ(H,U))
    (ht : ∀ x hx, Generates H t x hx) (s : Γ(H,⊤)) :
    ∃ r : R, ∀ (F : Type) [Field F] (p : R →+* F),
      value b s (spMap p ≫ i) trivial =
      value b t (spMap p ≫ i) (hi _) * p r := by
  obtain ⟨r,hr⟩ := regular_ratio b t ht s
  refine ⟨restrictToAffine i hi r,?_⟩
  intro F _ p
  let z := supp (spMap p)
  let a : O (i z) →+* F := (Scheme.stalkClosedPointTo (spMap p ≫ i)).hom
  have h (q : O (i z)) (v : stalk H (i z)) :
      b (i z) (q • v) = q * b (i z) v := map_smul (b (i z)) q v
  change a (b (i z) (germ H s (i z) trivial)) =
    a (b (i z) (germ H t (i z) (hi z))) * p (restrictToAffine i hi r)
  rw [← hr _ (hi z),h,map_mul,mul_comm]
  exact congrArg (_ * ·) (restrictToAffine_eval i hi p r)

omit hi in
theorem affine_frame [IsOpenImmersion i] (setup : Setup)
    (b : StalkCoordinates H) (t : Γ(H,⊤)) (ht : ∀ x, Generates H t (i x) trivial)
    (s : Γ(H,⊤)) :
    ∃ r : R, ∀ (F : Type) [Field F] (p : R →+* F),
      value b s (spMap p ≫ i) trivial / value b t (spMap p ≫ i) trivial = p r := by
  let U := i.opensRange
  let j : U ⟶ ⊤ := homOfLE le_top
  let v : Γ(H,U) := H.presheaf.map j.op t
  have hv (x) (h : x ∈ U) : germ H v x h = germ H t x trivial :=
    H.presheaf.germ_res_apply j x h t
  have hm (x) (h : x ∈ U) : Generates H v x h := by
    rw [Generates,hv]
    obtain ⟨y,rfl⟩ := h
    exact ht y
  obtain ⟨r,hr⟩ := ratio_on_affine i (fun x => Set.mem_range_self x) b v hm s
  refine ⟨r,?_⟩
  intro F _ p
  have hn := ((setup.fibre b (spMap p ≫ i)).unit t trivial (ht _)).ne_zero
  have he : value b v (spMap p ≫ i) (Set.mem_range_self _) =
      value b t (spMap p ≫ i) trivial := by
    unfold value
    erw [hv]
  rw [hr F p, he, mul_div_cancel_left₀ _ hn]
end RPH.ModelHeight.Fibre
