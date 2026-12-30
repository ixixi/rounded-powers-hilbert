module

public import RPH.ModelHeightHermitian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule

@[expose] public section


/-! The subsheaf whose germs at one point belong to a given submodule.
Factoring through this subsheaf detects generation after pullback. -/
noncomputable section
open CategoryTheory Opposite AlgebraicGeometry OAI.NumberTheory.Vojta
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {X Y : Scheme.{0}} {L : X.Modules} {M : Y.Modules}

def atStalk (x : X) (N : Submodule (O x) (stalk L x)) : SheafOfModules.Submodule L where
  obj U :=
    { carrier := {s | ∀ hx : x ∈ U.unop, germ L s x hx ∈ N}
      zero_mem' := by
        intro hx
        exact (congrArg (· ∈ N) (map_zero (L.presheaf.germ U.unop x hx).hom)).mpr N.zero_mem
      add_mem' := by
        intro a b ha hb hx
        exact (congrArg (· ∈ N) (map_add (L.presheaf.germ U.unop x hx).hom a b)).mpr
          (N.add_mem (ha hx) (hb hx))
      smul_mem' := by
        intro a b hb hx
        exact (congrArg (· ∈ N) ((presheaf L).germ_smul x U.unop hx a b)).mpr
          (N.smul_mem (X.presheaf.germ _ x hx a) (hb hx)) }
  map := by
    intro U V i s hs hx
    exact (congrArg (· ∈ N) (L.presheaf.germ_res_apply i.unop x hx s)).mpr (hs (i.unop.le hx))
  isSheaf := by
    intro U s hs hx
    obtain ⟨V,i,hi,hxV⟩ := hs x hx
    exact (congrArg (· ∈ N) (L.presheaf.germ_res_apply i x hxV s)).mp (hi hxV)

def subInclusion (N : SheafOfModules.Submodule L) : Scheme.Modules.Hom (X := X) N.toSheafOfModules L :=
  N.ι

variable (j : X ⟶ Y) (N : SheafOfModules.Submodule L)
    (φ : M ⟶ (Scheme.Modules.pushforward j).obj L)

def liftPush (h : ∀ (U : Y.Opens) (s : Γ(M,U)), φ.app U s ∈ N.obj (op (j ⁻¹ᵁ U))) :
    M ⟶ (Scheme.Modules.pushforward j).obj N.toSheafOfModules :=
  ⟨PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom
        { toFun := fun s => ⟨φ.app U.unop s,h U.unop s⟩
          map_zero' := Subtype.ext (map_zero (φ.app U.unop).hom)
          map_add' := fun s t => Subtype.ext (map_add (φ.app U.unop).hom s t) }
      naturality := by
        intro U V i
        apply AddCommGrpCat.ext
        intro s
        exact Subtype.ext (PresheafOfModules.naturality_apply φ.val i s) }
    (fun U r s => Subtype.ext (φ.app_smul r s))⟩

end RPH.ModelHeight
