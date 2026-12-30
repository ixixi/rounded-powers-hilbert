module

public import RPH.LogDerivation
public import RPH.HeightBigFibre

@[expose] public section


/-! Pointwise functions as a test sheaf for the two universal properties. -/
noncomputable section
open CategoryTheory Opposite AlgebraicGeometry OAI.NumberTheory.Vojta
open RPH.ModelHeight RPH.ModelHeight.Glue RPH.ModelHeight.Fibre
open scoped Classical
namespace RPH.LogForm
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ sp K} {M : X.Modules}

local instance (X : Scheme.{0}) (U : X.Opensᵒᵖ) :
    Module (X.ringCatSheaf.obj.obj U) ((rawAb X).obj U) :=
  Module.compHom (Glue.Functions (X := X) U.unop)
    (RingHom.pi (fun x : U.unop => (X.presheaf.germ U.unop x.val x.property).hom))

def toRaw (φ : ∀ z, stalk M z →ₗ[O z] O z) : M ⟶ raw X where
  val := {
    app := fun U => ModuleCat.ofHom {
      toFun := fun s (z : U.unop) => φ z.val (germ M s z.val z.property)
      map_add' := by
        intro s t
        funext z
        exact (congrArg (φ z.val) (map_add (M.presheaf.germ U.unop _ z.property).hom s t)).trans
          (map_add _ _ _)
      map_smul' := by
        intro r s
        funext z
        exact (congrArg (φ z.val) ((presheaf M).germ_smul _ _ z.property r s)).trans
          (map_smul _ _ _) }
    naturality := by
      intro U V i
      ext s
      funext z
      exact congrArg (φ z.val) (M.presheaf.germ_res_apply i.unop _ z.property s) }

def asRaw {U : X.Opens} (s : Γ(raw X,U)) : Glue.Functions U := s

abbrev AtDer (π : X ⟶ sp K) (z : X) :=
  let _ := (baseGerm π z).toAlgebra
  Derivation K (O z) (O z)

def rawDer (δ : ∀ z, AtDer π z) : Relative π (raw X) where
  d := fun {U} => {
    toFun := fun r (z : U.unop) => δ z.val (X.presheaf.germ U.unop _ z.property r)
    map_zero' := by
      funext z
      exact (congrArg (δ z.val) (map_zero (X.presheaf.germ _ _ z.property).hom)).trans (map_zero _)
    map_add' := by
      intro r s
      funext z
      exact (congrArg (δ z.val) (map_add (X.presheaf.germ _ _ z.property).hom r s)).trans
        (map_add _ _ _) }
  d_mul := by
    intro U r s
    funext z
    let _ := (baseGerm π z.val).toAlgebra
    exact (congrArg (δ z.val) (map_mul (X.presheaf.germ _ _ z.property).hom r s)).trans
      ((δ z.val).leibniz _ _)
  d_map := by
    intro U V i r
    funext z
    exact congrArg (δ z.val) (X.presheaf.germ_res_apply i.unop _ z.property r)
  d_app := by
    rintro ⟨U⟩ r
    funext z
    have h : π z.val ∈ U := z.property
    have ht : U = ⊤ := eq_top_iff.mpr fun a _ => (Subsingleton.elim (π z.val) a) ▸ h
    subst U
    let c := (Scheme.ΓSpecIso (.of K)).hom r
    have hc : (Scheme.ΓSpecIso (.of K)).inv c = r := by
      unfold c
      rw [← CommRingCat.comp_apply,Iso.hom_inv_id]
      rfl
    let _ := (baseGerm π z.val).toAlgebra
    change δ z.val (X.presheaf.germ ⊤ _ trivial (π.appTop r)) = 0
    rw [← hc]
    exact (δ z.val).map_algebraMap c

variable (h : M ⟶ raw X) (y : X)

def pointValue (s : stalk M y) : O y :=
  let t := M.presheaf.exists_germ_eq s
  asRaw (h.app t.choose t.choose_spec.choose_spec.choose) ⟨_,t.choose_spec.choose⟩

theorem pointValue_germ (U : X.Opens) (hu : y ∈ U) (s : Γ(M,U)) :
    pointValue h y (germ M s y hu) = asRaw (h.app U s) ⟨y,hu⟩ := by
  let t := M.presheaf.exists_germ_eq (germ M s y hu)
  obtain ⟨W,hw,i,j,he⟩ := M.presheaf.germ_eq y t.choose_spec.choose hu _ _
    t.choose_spec.choose_spec.choose_spec
  have e := (PresheafOfModules.naturality_apply h.val i.op t.choose_spec.choose_spec.choose).symm.trans
    ((congrArg (h.app W) he).trans (PresheafOfModules.naturality_apply h.val j.op s))
  exact congrFun (congrArg (asRaw (U := W)) e) ⟨y,hw⟩

def pointMap : stalk M y →ₗ[O y] O y where
  toFun := pointValue h y
  map_add' := by
    intro a b
    obtain ⟨U,hu,r,rfl⟩ := M.presheaf.exists_germ_eq a
    obtain ⟨W,hWU,hw,s,rfl⟩ := M.presheaf.exists_le_germ_eq b hu
    let i := homOfLE hWU
    let t := M.presheaf.map i.op r
    rw [← M.presheaf.germ_res_apply i y hw,← map_add]
    erw [pointValue_germ,pointValue_germ,pointValue_germ]
    exact congrFun (congrArg (asRaw (U := W)) (map_add (h.app W).hom t s)) ⟨y,hw⟩
  map_smul' := by
    intro a b
    obtain ⟨U,hu,r,rfl⟩ := X.presheaf.exists_germ_eq a
    obtain ⟨W,hWU,hw,s,rfl⟩ := M.presheaf.exists_le_germ_eq b hu
    let i := homOfLE hWU
    let t := X.presheaf.map i.op r
    rw [← X.presheaf.germ_res_apply i y hw]
    erw [← (presheaf M).germ_smul y W hw t s,pointValue_germ,pointValue_germ]
    exact congrFun (congrArg (asRaw (U := W)) (map_smul (h.val.app (op W)).hom (show X.ringCatSheaf.obj.obj (op W) from t) (show M.val.obj (op W) from s))) ⟨y,hw⟩

end RPH.LogForm
