module

public import RPH.HeightBigGlue

@[expose] public section


/-! The stalk map of a relative sheaf derivation. -/
noncomputable section
open CategoryTheory Opposite AlgebraicGeometry OAI.NumberTheory.Vojta
open RPH.ModelHeight
namespace RPH.LogForm
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {K : Type} [Field K] {X : Scheme.{0}} (π : X ⟶ sp K) {M : X.Modules}

abbrev Relative (M : X.Modules) :=
  PresheafOfModulesOfCommRing.Derivation (F := TopologicalSpace.Opens.map π.base) M.val π.c

def baseGerm (y : X) : K →+* O y :=
  (X.presheaf.germ ⊤ y trivial).hom.comp
    (π.appTop.hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom)

variable {π} (d : Relative π M) (y : X)

def stalkD (r : O y) : stalk M y :=
  let h := X.presheaf.exists_germ_eq r
  germ M (d.d h.choose_spec.choose_spec.choose) y h.choose_spec.choose

theorem stalkD_germ (U : X.Opens) (h : y ∈ U) (r : Γ(X,U)) :
    stalkD d y (X.presheaf.germ U y h r) = germ M (d.d r) y h := by
  let t := X.presheaf.exists_germ_eq (X.presheaf.germ U y h r)
  obtain ⟨W,hw,i,j,e⟩ := X.presheaf.germ_eq y t.choose_spec.choose h _ _
    t.choose_spec.choose_spec.choose_spec
  have hh := congrArg (fun a : Γ(X,W) => germ M (d.d a) y hw) e
  dsimp only at hh
  erw [d.d_map,d.d_map] at hh
  exact (M.presheaf.germ_res_apply i y hw (d.d t.choose_spec.choose_spec.choose)).symm.trans
    (hh.trans (M.presheaf.germ_res_apply j y hw (d.d r)))

theorem stalkD_rules (a b : O y) :
    stalkD d y (a + b) = stalkD d y a + stalkD d y b ∧
    stalkD d y (a * b) = a • stalkD d y b + b • stalkD d y a := by
  obtain ⟨U,hu,r,rfl⟩ := X.presheaf.exists_germ_eq a
  obtain ⟨W,hWU,hw,s,rfl⟩ := X.presheaf.exists_le_germ_eq b hu
  rw [← X.presheaf.germ_res_apply (homOfLE hWU) y hw,← map_add,← map_mul]
  simp only [stalkD_germ]
  let u := X.presheaf.map (homOfLE hWU).op r
  constructor
  · exact (congrArg (M.presheaf.germ W y hw) (map_add d.d u s)).trans (map_add _ _ _)
  exact (congrArg (M.presheaf.germ W y hw) (d.d_mul u s)).trans
    ((map_add _ _ _).trans (congrArg₂ (· + ·) ((presheaf M).germ_smul y W hw u (d.d s))
      ((presheaf M).germ_smul y W hw s (d.d u))))

theorem stalkD_const (a : K) : stalkD d y (baseGerm π y a) = 0 := by
  unfold baseGerm
  rw [RingHom.comp_apply]
  change stalkD d y (X.presheaf.germ ⊤ y trivial (π.appTop ((Scheme.ΓSpecIso (.of K)).inv a))) = 0
  erw [stalkD_germ d y ⊤ trivial]
  have h : d.d (π.appTop ((Scheme.ΓSpecIso (.of K)).inv a)) = 0 :=
    d.d_app (X := op ⊤) ((Scheme.ΓSpecIso (.of K)).inv a)
  rw [h]
  exact map_zero (M.presheaf.germ ⊤ y trivial).hom

theorem derive_stalk (φ : stalk M y →ₗ[O y] O y) :
    let _ := (baseGerm π y).toAlgebra
    ∃ δ : Derivation K (O y) (O y), ∀ r, δ r = φ (stalkD d y r) := by
  let _ := (baseGerm π y).toAlgebra
  have hd (a b : O y) : φ (stalkD d y (a * b)) =
      a • φ (stalkD d y b) + b • φ (stalkD d y a) := by
    rw [(stalkD_rules d y a b).2,map_add,map_smul,map_smul]
  refine ⟨Derivation.mk' {
    toFun := fun a => φ (stalkD d y a)
    map_add' := fun a b => by rw [(stalkD_rules d y a b).1,map_add]
    map_smul' := ?_ } hd,fun _ => rfl⟩
  intro a b
  rw [RingHom.id_apply,Algebra.smul_def,Algebra.smul_def,hd]
  change _ + b • φ (stalkD d y (baseGerm π y a)) = _
  rw [stalkD_const,map_zero,smul_zero,add_zero,smul_eq_mul]

end RPH.LogForm
