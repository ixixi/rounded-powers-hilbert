module

public import RPH.ModelHeightPencil
public import Mathlib.Topology.Sheaves.SheafOfFunctions
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule

@[expose] public section


/-! A line bundle from a choice of generating germs on a covering.
All functions below have values in the local rings, with scalar action
given by the germ of a regular function. -/
noncomputable section
open CategoryTheory Opposite AlgebraicGeometry OAI.NumberTheory.Vojta
open TopologicalSpace
open scoped Classical
namespace RPH.ModelHeight.Glue
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {X : Scheme.{0}} {U V : X.Opens}

abbrev Functions (U : X.Opens) := ∀ x : U, O (X := X) x.val

def rawAb (X : Scheme.{0}) : X.Opensᵒᵖ ⥤ Ab where
  obj U := AddCommGrpCat.of (Functions (X := X) U.unop)
  map {_ _} i := AddCommGrpCat.ofHom {
    toFun := fun s x => s ⟨x.val,i.unop.le x.property⟩
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def raw (X : Scheme.{0}) : X.Modules := by
  letI (U : X.Opensᵒᵖ) : Module (X.ringCatSheaf.obj.obj U) ((rawAb X).obj U) :=
    Module.compHom (Functions (X := X) U.unop)
      (RingHom.pi (fun x : U.unop => (X.presheaf.germ U.unop x.val x.property).hom))
  refine ⟨PresheafOfModules.ofPresheaf (rawAb X) ?_,?_⟩
  · intro U V i r s
    funext x
    change X.presheaf.germ _ _ (i.unop.le x.property) r *
        (show Functions U.unop from s) ⟨x.val,_⟩ =
      X.presheaf.germ _ _ x.property (X.presheaf.map i r) * _
    erw [X.presheaf.germ_res_apply i.unop]
    rfl
  · apply CategoryTheory.Presheaf.isSheaf_of_isSheaf_comp _
      (s := CategoryTheory.forget AddCommGrpCat)
    exact TopCat.Presheaf.toTypes_isSheaf (X : TopCat) (fun x => O (X := X) x)

structure Frames (X : Scheme.{0}) where
  chart : Bool → X.Opens
  v : Bool → ∀ x : X, O (X := X) x
  unit : ∀ i x, x ∈ chart i → IsUnit (v i x)
  cover : ∀ x : X, ∃ i, x ∈ chart i

namespace Frames
variable (F : Frames X)

/-- Membership is checked in every chart containing the point. -/
def Regular (s : Functions U) : Prop :=
  ∀ (i : Bool) (x : X) (_ : x ∈ U) (_ : x ∈ F.chart i),
    ∃ (W : X.Opens) (_ : x ∈ W) (h : W ≤ U) (a : Γ(X,W)),
      ∀ y (hy : y ∈ W), s ⟨y,h hy⟩ = X.presheaf.germ W y hy a * F.v i y

def sub : SheafOfModules.Submodule (raw X) where
  obj U := {
    carrier := {s | F.Regular (U := U.unop) s}
    zero_mem' := by
      intro i x hx _
      exact ⟨U.unop,hx,le_rfl,0,fun y hy => by
        change 0 = _ * _
        rw [map_zero,zero_mul]⟩
    add_mem' := by
      intro s t hs ht i x hx h
      obtain ⟨A,hA,iA,a,ha⟩ := hs i x hx h
      obtain ⟨B,hB,iB,b,hb⟩ := ht i x hx h
      let p : A ⊓ B ⟶ A := homOfLE inf_le_left
      let q : A ⊓ B ⟶ B := homOfLE inf_le_right
      refine ⟨A ⊓ B,⟨hA,hB⟩,p.le.trans iA,X.presheaf.map p.op a + X.presheaf.map q.op b,
        fun y hy => ?_⟩
      rw [map_add,X.presheaf.germ_res_apply,X.presheaf.germ_res_apply,add_mul]
      exact congrArg₂ (· + ·) (ha y hy.1) (hb y hy.2)
    smul_mem' := by
      intro r s hs i x hx h
      obtain ⟨A,hA,iA,a,ha⟩ := hs i x hx h
      let p := homOfLE iA
      refine ⟨A,hA,iA,X.presheaf.map p.op r * a,fun y hy => ?_⟩
      erw [map_mul,X.presheaf.germ_res_apply,mul_assoc,← ha]
      rfl }
  map := by
    intro U V i s hs k x hx h
    obtain ⟨W,hW,iW,a,ha⟩ := hs k x (i.unop.le hx) h
    let p : W ⊓ V.unop ⟶ W := homOfLE inf_le_left
    refine ⟨W ⊓ V.unop,⟨hW,hx⟩,inf_le_right,X.presheaf.map p.op a,fun y hy => ?_⟩
    rw [X.presheaf.germ_res_apply]
    exact ha y hy.1
  isSheaf := by
    intro U s hs i x hx h
    obtain ⟨V,j,hj,hxV⟩ := hs x hx
    obtain ⟨W,hW,iW,a,ha⟩ := hj i x hxV h
    exact ⟨W,hW,iW.trans j.le,a,ha⟩

abbrev bundle : X.Modules := F.sub.toSheafOfModules

theorem represent (i : Bool) (hu : U ≤ F.chart i) (s : Functions U) (hs : F.Regular s) :
    ∃ a : Γ(X,U), ∀ x (hx : x ∈ U),
      s ⟨x,hx⟩ = X.presheaf.germ U x hx a * F.v i x := by
  choose W hW h a ha using fun x : U => hs i x.val x.property (hu x.property)
  have hcover : U ≤ iSup W := by
    intro x hx
    exact Opens.mem_iSup.mpr ⟨⟨x,hx⟩,hW ⟨x,hx⟩⟩
  have hc : TopCat.Presheaf.IsCompatible X.presheaf W a := by
    intro x y
    apply TopCat.Presheaf.section_ext X.sheaf
    intro z hz
    erw [X.presheaf.germ_res_apply,X.presheaf.germ_res_apply]
    apply (F.unit i z (hu (h x hz.1))).mul_right_cancel
    exact (ha x z hz.1).symm.trans (ha y z hz.2)
  obtain ⟨r,hr,_⟩ := TopCat.Sheaf.existsUnique_gluing' X.sheaf W U
    (fun x => homOfLE (h x)) hcover a hc
  refine ⟨r,fun x hx => ?_⟩
  let z : U := ⟨x,hx⟩
  erw [← X.presheaf.germ_res_apply (homOfLE (h z)) x (hW z),hr]
  exact ha z x (hW z)

end Frames
end RPH.ModelHeight.Glue
