module

public import RPH.ModelHeightStalk

@[expose] public section


/-! A generator on an arithmetic model stays a generator on its
generic fibre, directly from the adjunction for sheaves of modules. -/
noncomputable section
open CategoryTheory Opposite AlgebraicGeometry OAI.NumberTheory.Vojta
open TopologicalSpace
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {X Y : Scheme.{0}} {L : X.Modules} {M : Y.Modules} {j : X ⟶ Y}

/-- A multiple relation in a stalk can be witnessed in a neighbourhood. -/
theorem section_multiple {U V : Y.Opens} (s : Γ(M,U)) (t : Γ(M,V))
    (y : Y) (hy : y ∈ U) (hv : y ∈ V) (hs : Generates M s y hy) :
    ∃ (W : Y.Opens) (_ : y ∈ W) (i : W ⟶ U) (k : W ⟶ V) (r : Γ(Y,W)),
      M.presheaf.map k.op t = r • M.presheaf.map i.op s := by
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp
    (show germ M t y hv ∈ Submodule.span (O y) {germ M s y hy} by rw [hs]; exact Submodule.mem_top)
  obtain ⟨Z,hzu,hz,g,rfl⟩ := Y.presheaf.exists_le_germ_eq a hy
  let i := homOfLE hzu
  have he : germ M (g • M.presheaf.map i.op s) y hz = germ M t y hv :=
    ((presheaf M).germ_smul y Z hz g _).trans ((congrArg (Y.presheaf.germ Z y hz g • ·)
        (M.presheaf.germ_res_apply i y hz s)).trans ha)
  obtain ⟨W,hw,l,k,h⟩ := M.presheaf.germ_eq y hz hv _ _ he
  exact ⟨W,hw,l ≫ i,k,Y.presheaf.map l.op g,by rw [← h, M.map_smul,op_comp,Functor.map_comp];rfl⟩

theorem push_relation (φ : M ⟶ (Scheme.Modules.pushforward j).obj L)
    {U V : Y.Opens} (s : Γ(M,U)) (t : Γ(M,V))
    (x : X) (hu : j x ∈ U) (hv : j x ∈ V) (hs : Generates M s (j x) hu) :
    germ L (φ.app V t) x hv ∈ Submodule.span (O x) {germ L (φ.app U s) x hu} := by
  obtain ⟨W,hw,i,k,r,h⟩ := section_multiple s t _ hu hv hs
  let i' := (Opens.map j.base).map i
  let k' := (Opens.map j.base).map k
  have h' : L.presheaf.map k'.op (φ.app V t) =
      j.app W r • L.presheaf.map i'.op (φ.app U s) := by
    have h₁ : φ.app W (M.presheaf.map k.op t) = L.presheaf.map k'.op (φ.app V t) :=
      PresheafOfModules.naturality_apply φ.val k.op t
    have h₂ : φ.app W (M.presheaf.map i.op s) = L.presheaf.map i'.op (φ.app U s) :=
      PresheafOfModules.naturality_apply φ.val i.op s
    rw [← h₁,h,Scheme.Modules.Hom.app_smul]
    exact congrArg (fun u : Γ(L,j ⁻¹ᵁ W) => j.app W r • u) h₂
  refine Submodule.mem_span_singleton.mpr ⟨X.presheaf.germ _ x hw (j.app W r),?_⟩
  exact (congrArg (X.presheaf.germ _ x hw (j.app W r) • ·)
    (L.presheaf.germ_res_apply i' x hw (φ.app U s)).symm).trans
    (((presheaf L).germ_smul x _ hw (j.app W r) _).symm.trans
    ((congrArg (L.presheaf.germ _ x hw) h'.symm).trans
      (L.presheaf.germ_res_apply k' x hw (φ.app V t))))

theorem pull_generator (e : pb j M ≅ L) {U : Y.Opens} (s : Γ(M,U))
    (x : X) (hu : j x ∈ U) (hs : Generates M s (j x) hu) :
    Generates L (((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _ e.hom).app U s)
      x hu := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction j
  let φ := adj.homEquiv _ _ e.hom
  let P := Submodule.span (O x) {germ L (φ.app U s) x hu}
  let N := atStalk x P
  have h : ∀ (V : Y.Opens) (t : Γ(M,V)), φ.app V t ∈ N.obj (op (j ⁻¹ᵁ V)) :=
    fun _ t hv => push_relation φ s t x hu hv hs
  let ψ := liftPush j N φ h
  let f : Scheme.Modules.Hom (X := X) L N.toSheafOfModules := e.inv ≫ (adj.homEquiv _ _).symm ψ
  have hφ : ψ ≫ (Scheme.Modules.pushforward j).map (subInclusion N) = φ := by
    apply Scheme.Modules.hom_ext
    intro V
    rfl
  have hf : f ≫ subInclusion N = 𝟙 L := by
    change (e.inv ≫ (adj.homEquiv _ _).symm ψ) ≫ subInclusion N = 𝟙 L
    erw [Category.assoc,← adj.homEquiv_naturality_right_symm,hφ]
    exact (congrArg (e.inv ≫ ·) ((adj.homEquiv _ _).symm_apply_apply e.hom)).trans e.inv_hom_id
  change P = ⊤
  apply top_unique
  intro a _
  obtain ⟨V,hv,t,rfl⟩ := L.presheaf.exists_germ_eq a
  have ht : (subInclusion N).app V (f.app V t) = t :=
    congrArg (fun g : L ⟶ L => g.app V t) hf
  have ht' : (subInclusion N).app V (f.app V t) ∈ N.obj (op V) :=
    (show N.obj (op V) from f.app V t).property
  exact (congrArg (· ∈ P) (congrArg (L.presheaf.germ V x hv) ht)).mp (ht' hv)

namespace Metric
variable {K I : Type} [Field K] [NumberField K] {π : X ⟶ sp K}
    (d : Metric π L) (s : I → Γ(d.m.ext,⊤))

omit [NumberField K] in
theorem generic_generation (hs : ∀ y : d.m.Y, ∃ i, Generates d.m.ext (s i) y trivial) :
    d.GenericGeneration s := by
  intro x
  obtain ⟨i,h⟩ := hs (d.m.j x)
  exact ⟨i,pull_generator d.m.ident (s i) x trivial h⟩

end Metric
end RPH.ModelHeight
