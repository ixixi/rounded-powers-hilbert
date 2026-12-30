module

public import RPH.ModelHeightPull
public import RPH.ModelHeightPencil

@[expose] public section


/-! Section ratios are functorial through the adjunction over an
arbitrary field-valued point, even on the arithmetic model. -/
noncomputable section
open CategoryTheory Opposite AlgebraicGeometry OAI.NumberTheory.Vojta
open TopologicalSpace
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {X Y : Scheme.{0}} {L : X.Modules} {M : Y.Modules}
    {j : X ⟶ Y} {Ω : Type} [Field Ω]

abbrev inverseSection (e : pb j M ≅ L) (s : Γ(M,⊤)) : Γ(L,⊤) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _ e.hom).app ⊤ s

def Ratio (x : sp Ω ⟶ X) (t s : Γ(L,⊤)) (w : Ω) : Prop :=
  ∃ r : O (supp x), r • germ L t (supp x) trivial = germ L s (supp x) trivial ∧
    Scheme.stalkClosedPointTo x r = w

theorem push_scalar (φ : M ⟶ (Scheme.Modules.pushforward j).obj L)
    (s t : Γ(M,⊤)) (x : X) (a : O (j x))
    (ha : a • germ M s (j x) trivial = germ M t (j x) trivial) :
    j.stalkMap x a • germ L (φ.app ⊤ s) x trivial = germ L (φ.app ⊤ t) x trivial := by
  obtain ⟨Z,hz,g,rfl⟩ := Y.presheaf.exists_germ_eq a
  let i : Z ⟶ ⊤ := homOfLE le_top
  have he : germ M (g • M.presheaf.map i.op s) (j x) hz = germ M t (j x) trivial :=
    ((presheaf M).germ_smul _ Z hz g _).trans ((congrArg (Y.presheaf.germ Z _ hz g • ·)
        (M.presheaf.germ_res_apply i _ hz s)).trans ha)
  obtain ⟨W,hw,l,k,h⟩ := M.presheaf.germ_eq (V := ⊤) (j x) hz trivial _ _ he
  let r := Y.presheaf.map l.op g
  have ht : M.presheaf.map k.op t = r • M.presheaf.map k.op s := by
    rw [← h,M.map_smul,show k = l ≫ i from Subsingleton.elim _ _,op_comp,Functor.map_comp]
    rfl
  let k' := (Opens.map j.base).map k
  have h' : L.presheaf.map k'.op (φ.app ⊤ t) =
      j.app W r • L.presheaf.map k'.op (φ.app ⊤ s) := by
    have h₁ (u) : φ.app W (M.presheaf.map k.op u) = L.presheaf.map k'.op (φ.app ⊤ u) :=
      PresheafOfModules.naturality_apply φ.val k.op u
    rw [← h₁,ht,Scheme.Modules.Hom.app_smul]
    exact congrArg (fun u : Γ(L,j ⁻¹ᵁ W) => j.app W r • u) (h₁ s)
  have hr : j.stalkMap x (Y.presheaf.germ Z _ hz g) = X.presheaf.germ _ x hw (j.app W r) :=
    (congrArg (j.stalkMap x) (Y.presheaf.germ_res_apply l _ hw g).symm).trans
      (j.germ_stalkMap_apply W x hw r)
  rw [hr]
  exact (congrArg (X.presheaf.germ _ x hw (j.app W r) • ·)
    (L.presheaf.germ_res_apply k' x hw (φ.app ⊤ s)).symm).trans
    (((presheaf L).germ_smul x _ hw (j.app W r) _).symm.trans
    ((congrArg (L.presheaf.germ _ x hw) h'.symm).trans
      (L.presheaf.germ_res_apply k' x hw (φ.app ⊤ t))))

set_option maxHeartbeats 800000 in
theorem Ratio.inverse {s t : Γ(M,⊤)} {x : sp Ω ⟶ X} {w : Ω}
    (h : Ratio (x ≫ j) t s w) (e : pb j M ≅ L) :
    Ratio x (inverseSection e t) (inverseSection e s) w := by
  obtain ⟨r,hr,rfl⟩ := h
  refine ⟨j.stalkMap _ r,push_scalar ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _ e.hom) t s (supp x) r hr,?_⟩
  rw [Scheme.stalkClosedPointTo_comp]
  rfl

theorem Ratio.value {s t : Γ(L,⊤)} {x : sp Ω ⟶ X} {w : Ω}
    (h : Ratio x t s w) (ht : Generates L t (supp x) trivial)
    (setup : Setup) (b : StalkCoordinates L) :
    OAI.NumberTheory.Vojta.value b s x trivial /
      OAI.NumberTheory.Vojta.value b t x trivial = w := by
  obtain ⟨r,hr,rfl⟩ := h
  apply (div_eq_iff ((setup.fibre b x).unit t trivial ht).ne_zero).mpr
  let a := (Scheme.stalkClosedPointTo x).hom
  change a (b _ (germ L s _ trivial)) = a r * a (b _ (germ L t _ trivial))
  rw [← hr, map_smul, smul_eq_mul, map_mul]

theorem Pencil.at_value (A : Pencil) (w : Ω) :
    Ratio (atValue w ≫ ProjectiveLine.chart) (A.s false) (A.s true) w := by
  let p := Polynomial.eval₂RingHom (Int.castRingHom Ω) w
  obtain ⟨r,hr,he⟩ := A.ratio (supp (spMap p))
  refine ⟨r,hr.symm,?_⟩
  let R := CommRingCat.of (Polynomial ℤ)
  have hh : (Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.germ ⊤ _ trivial ≫
      Scheme.stalkClosedPointTo (spMap p) = CommRingCat.ofHom p := by
    erw [Scheme.germ_stalkClosedPointTo_Spec,Iso.inv_hom_id_assoc]
  have hv := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hh) Polynomial.X
  change Scheme.stalkClosedPointTo (spMap p ≫ ProjectiveLine.chart) r = w
  rw [Scheme.stalkClosedPointTo_comp]
  change Scheme.stalkClosedPointTo (spMap p) (ProjectiveLine.chart.stalkMap _ r) = w
  rw [he]
  exact hv.trans (Polynomial.eval₂_X _ _)

end RPH.ModelHeight
