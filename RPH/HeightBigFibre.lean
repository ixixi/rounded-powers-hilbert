module

public import OAI.NumberTheory.Vojta.Statements
public import Mathlib.Topology.Sheaves.Sheafify

@[expose] public section


/-! Evaluation of products of sections. The tensor product in the source
statement is a sheafification. We construct evaluations on stalks before
taking tensor powers, so no surjectivity on global sections is required. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Vojta
open TopologicalSpace Opposite
open scoped Classical TensorProduct
namespace RPH.ModelHeight.Fibre
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {Ω : Type} [Field Ω] {X : Scheme.{0}}
abbrev Pre (X : Scheme.{0}) :=
  PresheafOfModules.{0} (X.presheaf ⋙ forget₂ _ RingCat)
abbrev fibre (P : Pre X) (x : X) : Type := ↑(TopCat.Presheaf.stalk P.presheaf x)
abbrev atGerm (P : Pre X) (x : X) (U : X.Opens) (h : x ∈ U)
    (s : P.obj (op U)) : fibre P x := TopCat.Presheaf.germ P.presheaf U x h s

variable {x : X} {σ : O x →+* Ω} {P Q : Pre X}

structure Eval (P : Pre X) (σ : O x →+* Ω) where
  eval : fibre P x →+ Ω
  smul (r : O x) (s : fibre P x) : eval (r • s) = σ r * eval s

structure LocalEval (P : Pre X) (σ : O x →+* Ω) where
  eval (U : X.Opens) (h : x ∈ U) : P.obj (op U) →+ Ω
  smul (U : X.Opens) (h : x ∈ U) (r : Γ(X,U)) (s : P.obj (op U)) :
    eval U h (r • s) = σ (X.presheaf.germ U x h r) * eval U h s
  res {U V : X.Opens} (i : V ⟶ U) (h : x ∈ V) (s : P.obj (op U)) :
    eval V h (P.map i.op s) = eval U (i.le h) s

set_option backward.isDefEq.respectTransparency false in
def LocalEval.cocone (b : LocalEval P σ) :
    Cocone ((OpenNhds.inclusion x).op ⋙ P.presheaf) where
  pt := AddCommGrpCat.of Ω
  ι :=
    { app := fun U => AddCommGrpCat.ofHom (b.eval U.unop.1 U.unop.2)
      naturality := by
        intro U V i
        ext s
        exact (b.res (OpenNhds.inclusion x |>.map i.unop) V.unop.2 s) }

def LocalEval.desc (b : LocalEval P σ) : fibre P x →+ Ω :=
  (colimit.desc _ b.cocone).hom

theorem LocalEval.desc_germ (b : LocalEval P σ)
    (U : X.Opens) (h : x ∈ U) (s : P.obj (op U)) :
    b.desc (atGerm P x U h s) = b.eval U h s := by
  exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
    (colimit.ι_desc b.cocone (op ⟨U,h⟩))) s

set_option backward.isDefEq.respectTransparency false in
def LocalEval.toEval (b : LocalEval P σ) : Eval P σ where
  eval := b.desc
  smul := by
    intro r s
    obtain ⟨V,hV,t,rfl⟩ := X.presheaf.exists_germ_eq r
    obtain ⟨U,hUV,hU,u,rfl⟩ := TopCat.Presheaf.exists_le_germ_eq P.presheaf s hV
    rw [← X.presheaf.germ_res_apply (homOfLE hUV) x hU, ← P.germ_smul]
    exact (b.desc_germ _ _ _).trans ((b.smul _ _ _ _).trans
      (congrArg (_ * ·) (b.desc_germ _ _ _).symm))

def Eval.localEval (b : Eval P σ) : LocalEval P σ where
  eval U h := b.eval.comp (TopCat.Presheaf.germ P.presheaf U x h).hom
  smul U h r s := (congrArg b.eval (P.germ_smul x U h r s)).trans (b.smul _ _)
  res i h s := congrArg b.eval (TopCat.Presheaf.germ_res_apply P.presheaf i x h s)

def unit (σ : O x →+* Ω) : LocalEval (presheaf (SheafOfModules.unit X.ringCatSheaf)) σ where
  eval U h := (σ.comp (X.presheaf.germ U x h).hom).toAddMonoidHom
  smul U h r s := map_mul (σ.comp (X.presheaf.germ U x h).hom) r s
  res i h s := congrArg σ (X.presheaf.germ_res_apply i x h s)


abbrev scalar (σ : O x →+* Ω) (U : X.Opens) (h : x ∈ U) :=
  σ.comp (X.presheaf.germ U x h).hom

def LocalEval.linear (b : LocalEval P σ) (U : X.Opens) (h : x ∈ U) :
    P.obj (op U) →ₛₗ[scalar σ U h] Ω where
  toFun := b.eval U h
  map_add' := map_add _
  map_smul' := b.smul U h

def LocalEval.product (b : LocalEval P σ) (c : LocalEval Q σ) (U : X.Opens) (h : x ∈ U) :
    (P.obj (op U) ⊗[Γ(X,U)] Q.obj (op U)) →ₛₗ[scalar σ U h] Ω :=
  TensorProduct.lift (((LinearMap.mul Ω Ω).compl₂ (c.linear U h)).comp (b.linear U h))

open MonoidalCategory in
abbrev prodPre (P Q : Pre X) : Pre X := (P ⊗ Q :)

set_option backward.isDefEq.respectTransparency false in
def LocalEval.mul (b : LocalEval P σ) (c : LocalEval Q σ) : LocalEval (prodPre P Q) σ where
  eval U h := (b.product c U h).toAddMonoidHom
  smul U h r s := (b.product c U h).map_smulₛₗ r s
  res := by
    intro U V i h s
    induction s using TensorProduct.inductionOn with
    | add y z hy hz => rw [map_add,map_add,map_add,hy,hz]
    | tmul y z =>
      change b.eval V h (P.map i.op y) * c.eval V h (Q.map i.op z) =
        b.eval U _ y * c.eval U _ z
      rw [b.res,c.res]

abbrev sheaf (P : Pre X) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj P

abbrev sectionMap (P : Pre X) (U : X.Opens) :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app P).app (op U)

abbrev onStalk (P : Pre X) (x : X) :
    TopCat.Presheaf.stalk P.presheaf x ⟶ (sheaf P).presheaf.stalk x :=
  (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
    (toSheafify (Opens.grothendieckTopology X) P.presheaf)

instance (P : Pre X) (x : X) : IsIso (onStalk P x) :=
  TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat P.presheaf

theorem onStalk_germ (P : Pre X) (U : X.Opens) (h : x ∈ U) (s : P.obj (op U)) :
    onStalk P x (atGerm P x U h s) = germ (sheaf P) (sectionMap P U s) x h :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x h
    (toSheafify (Opens.grothendieckTopology X) P.presheaf) s

set_option backward.isDefEq.respectTransparency false in
theorem onStalk_smul (P : Pre X) (r : O x) (s : fibre P x) :
    onStalk P x (r • s) = r • onStalk P x s := by
  obtain ⟨V,hV,t,rfl⟩ := X.presheaf.exists_germ_eq r
  obtain ⟨U,hUV,hU,u,rfl⟩ := TopCat.Presheaf.exists_le_germ_eq P.presheaf s hV
  rw [← X.presheaf.germ_res_apply (homOfLE hUV) x hU, ← P.germ_smul]
  let r' := X.presheaf.map (homOfLE hUV).op t
  let u' : P.obj (op U) := u
  change onStalk P x (atGerm P x U hU (r' • u')) =
    X.presheaf.germ U x hU r' • onStalk P x (atGerm P x U hU u')
  rw [onStalk_germ,onStalk_germ,map_smul]
  exact (presheaf (sheaf P)).germ_smul x U hU r' (sectionMap P U u')

def LocalEval.extend (b : LocalEval P σ) : Eval (presheaf (sheaf P)) σ where
  eval := b.desc.comp (inv (onStalk P x)).hom
  smul := by
    intro r s
    let t := inv (onStalk P x) s
    have ht : onStalk P x t = s := IsIso.inv_hom_id_apply _ _
    rw [← ht]
    change b.desc (inv (onStalk P x) (r • onStalk P x t)) = σ r * b.desc (inv (onStalk P x) (onStalk P x t))
    erw [← onStalk_smul]
    erw [IsIso.hom_inv_id_apply,IsIso.hom_inv_id_apply]
    exact b.toEval.smul r t

theorem LocalEval.extend_germ (b : LocalEval P σ) (U : X.Opens) (h : x ∈ U)
    (s : P.obj (op U)) :
    b.extend.eval (germ (sheaf P) (sectionMap P U s) x h) = b.eval U h s := by
  rw [← onStalk_germ]
  exact (congrArg b.desc (IsIso.hom_inv_id_apply (onStalk P x) _)).trans (b.desc_germ U h s)

end RPH.ModelHeight.Fibre
