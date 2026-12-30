module

public import RPH.ModelHeightPencil

@[expose] public section


/-! A global section which freely generates sections over every subopen
provides a trivialization in the sense of the fixed-field input. -/
noncomputable section
open CategoryTheory Opposite AlgebraicGeometry OAI.NumberTheory.Vojta
open scoped Classical
namespace RPH.ModelHeight.Glue
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {X : Scheme.{0}} {L : X.Modules} (s : Γ(L,⊤))

abbrev sec (V : X.Opens) : Γ(L,V) :=
  L.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op s

def FreeOn (U : X.Opens) : Prop :=
  ∀ V : X.Opens, V ≤ U → Function.Bijective (fun r : Γ(X,V) => r • sec s V)

set_option maxHeartbeats 800000 in
theorem trivialization (U : X.Opens) (h : FreeOn s U) :
    Nonempty (SheafOfModules.over L U ≅ SheafOfModules.unit _) := by
  let M := SheafOfModules.over L U
  let a : M.sections := PresheafOfModules.sectionsMk
    (fun V : (Over U)ᵒᵖ => sec s V.unop.left) (by
      intro V W i
      let p : W.unop.left ⟶ V.unop.left := i.unop.left
      let q : V.unop.left ⟶ ⊤ := homOfLE le_top
      exact (L.val.map_comp_apply q.op p.op s).symm.trans
        (L.val.congr_map_apply (Subsingleton.elim _ _) _))
  let ψ := M.unitHomEquiv.symm a
  have isIso (V : (Over U)ᵒᵖ) : IsIso (ψ.val.app V) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact h V.unop.left V.unop.hom.le
  let N := SheafOfModules.unit (X.ringCatSheaf.over U)
  let e : N.val ≅ M.val := PresheafOfModules.isoMk (fun V => asIso (ψ.val.app V))
    (fun _ _ i => ψ.val.naturality i)
  let b : N ≅ M := (SheafOfModules.fullyFaithfulForget (X.ringCatSheaf.over U)).preimageIso
    (X := N) (Y := M) e
  exact ⟨b.symm⟩

theorem generator (U : X.Opens) (h : FreeOn s U) (x : X) (hx : x ∈ U) :
    Generates L s x trivial := by
  apply eq_top_iff.mpr
  intro v _
  obtain ⟨V,hV,hxV,t,rfl⟩ := L.presheaf.exists_le_germ_eq v hx
  obtain ⟨r,hr⟩ := (h V hV).surjective t
  refine Submodule.mem_span_singleton.mpr ⟨X.presheaf.germ V x hxV r,?_⟩
  let i : V ⟶ ⊤ := homOfLE le_top
  exact (congrArg (X.presheaf.germ _ x hxV r • ·)
    (L.presheaf.germ_res_apply i x hxV s).symm).trans
    (((presheaf L).germ_smul x V hxV r (sec s V)).symm.trans
      (congrArg (L.presheaf.germ V x hxV) hr))

end RPH.ModelHeight.Glue
