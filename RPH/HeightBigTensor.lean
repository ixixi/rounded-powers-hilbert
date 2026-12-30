module

public import RPH.HeightBigFibre
public import RPH.ModelHeightRatio

@[expose] public section


/-! The ordinary tensor product of two global sections generates wherever
both factors do, and their scalar relations multiply on every stalk. -/
noncomputable section
open CategoryTheory Opposite AlgebraicGeometry OAI.NumberTheory.Vojta
open scoped Classical TensorProduct
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {X : Scheme.{0}} {L M : X.Modules} {x : X} {Ω : Type} [Field Ω]
open Fibre

def tensorSection (s : Γ(L,⊤)) (t : Γ(M,⊤)) : Γ(tensor L M,⊤) :=
  sectionMap _ ⊤ (s ⊗ₜ[Γ(X,⊤)] t)

namespace Fibre
variable (σ : O x →+* Ω)

def stalkCoord (b : StalkCoordinates L) : Eval (presheaf L) σ where
  eval := σ.toAddMonoidHom.comp (b x).toLinearMap.toAddMonoidHom
  smul := by
    intro r v
    change σ (b x (r • v)) = σ r * σ (b x v)
    erw [map_smul (b x) r v,smul_eq_mul,map_mul]
    rfl

theorem stalkCoord_ne (b : StalkCoordinates L) {s : Γ(L,⊤)}
    (hs : Generates L s x trivial) :
    (stalkCoord σ b).localEval.eval ⊤ trivial s ≠ 0 := by
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp
    (show (b x).symm 1 ∈ Submodule.span (O x) {germ L s x trivial} by
      rw [hs]
      exact Submodule.mem_top)
  intro h
  change σ (b x (germ L s x trivial)) = 0 at h
  have he := congrArg σ (congrArg (b x) hr)
  rw [map_smul,smul_eq_mul,map_mul,h,mul_zero,LinearEquiv.apply_symm_apply,map_one] at he
  exact zero_ne_one he

theorem generates_of_eval [IsLocalHom σ] (b : StalkCoordinates L)
    (e : Eval (presheaf L) σ) (s : Γ(L,⊤)) (h : e.eval (germ L s x trivial) ≠ 0) :
    Generates L s x trivial := by
  have he (v : stalk L x) : b x v • (b x).symm 1 = v := by
    apply (b x).injective
    rw [map_smul,smul_eq_mul,LinearEquiv.apply_symm_apply,mul_one]
  have hu : IsUnit (b x (germ L s x trivial)) := by
    apply isUnit_of_map_unit σ
    apply isUnit_iff_ne_zero.mpr
    intro hz
    apply h
    exact (congrArg e.eval (he _).symm).trans ((e.smul _ _).trans (by rw [hz, zero_mul]))
  change Submodule.span (O x) {germ L s x trivial} = ⊤
  rw [← he (germ L s x trivial),Submodule.span_singleton_smul_eq hu]
  exact eq_top_iff.mpr fun v _ => Submodule.mem_span_singleton.mpr ⟨_,he v⟩

end Fibre

theorem tensor_generates (setup : Setup) (hl : IsLine L) (hm : IsLine M)
    {s : Γ(L,⊤)} {t : Γ(M,⊤)} {x : X}
    (hs : Generates L s x trivial) (ht : Generates M t x trivial) :
    Generates (tensor L M) (tensorSection s t) x trivial := by
  obtain ⟨b⟩ := (setup.line X).coords L hl
  obtain ⟨c⟩ := (setup.line X).coords M hm
  obtain ⟨d⟩ := (setup.line X).coords _ ((setup.line X).tensor_line _ _ hl hm)
  let σ := IsLocalRing.residue (O x)
  let e := (stalkCoord σ b).localEval.mul (stalkCoord σ c).localEval
  apply generates_of_eval σ d e.extend
  exact (e.extend_germ ⊤ trivial (s ⊗ₜ[Γ(X,⊤)] t)).symm ▸
    mul_ne_zero (stalkCoord_ne σ b hs) (stalkCoord_ne σ c ht)

namespace Fibre

theorem scalar_witness {s t : Γ(L,⊤)} {a : O x}
    (h : a • germ L s x trivial = germ L t x trivial) :
    ∃ W : X.Opens, x ∈ W ∧ ∀ (V : X.Opens) (hv : x ∈ V) (_ : V ⟶ W) (i : V ⟶ ⊤),
      ∃ r : Γ(X,V), X.presheaf.germ V x hv r = a ∧
        L.presheaf.map i.op t = r • L.presheaf.map i.op s := by
  obtain ⟨Z,hz,g,rfl⟩ := X.presheaf.exists_germ_eq a
  let j : Z ⟶ ⊤ := homOfLE le_top
  have he : germ L (g • L.presheaf.map j.op s) x hz = germ L t x trivial :=
    ((presheaf L).germ_smul x Z hz g _).trans ((congrArg (X.presheaf.germ Z x hz g • ·)
        (L.presheaf.germ_res_apply j _ hz s)).trans h)
  obtain ⟨W,hw,l,k,h'⟩ := L.presheaf.germ_eq (V := ⊤) x hz trivial _ _ he
  refine ⟨W,hw,fun V hv p i => ⟨X.presheaf.map (p ≫ l).op g,
    X.presheaf.germ_res_apply (p ≫ l) x hv g,?_⟩⟩
  have hm : L.presheaf.map i.op t = L.presheaf.map (p ≫ l).op (g • L.presheaf.map j.op s) := by
    rw [show i = p ≫ k from Subsingleton.elim _ _,op_comp,op_comp,Functor.map_comp,Functor.map_comp]
    exact congrArg (L.presheaf.map p.op) h'.symm
  rw [hm,L.map_smul,show i.op = j.op ≫ (p ≫ l).op from Subsingleton.elim _ _,L.presheaf.map_comp j.op (p ≫ l).op]
  rfl

theorem tensor_germ (s : Γ(L,⊤)) (t : Γ(M,⊤)) (V : X.Opens) (hv : x ∈ V) (i : V ⟶ ⊤) :
    let P := prodPre (presheaf L) (presheaf M)
    germ (tensor L M) (tensorSection s t) x trivial =
      onStalk P x (atGerm P x V hv
        ((L.presheaf.map i.op s) ⊗ₜ[Γ(X,V)] (M.presheaf.map i.op t))) := by
  let P := prodPre (presheaf L) (presheaf M)
  exact (onStalk_germ P ⊤ trivial (s ⊗ₜ[Γ(X,⊤)] t)).symm.trans
    (congrArg (onStalk P x) (TopCat.Presheaf.germ_res_apply P.presheaf i x hv (s ⊗ₜ[Γ(X,⊤)] t)).symm)

theorem tensor_scalar {s t : Γ(L,⊤)} {u v : Γ(M,⊤)} {a b : O x}
    (h : a • germ L s x trivial = germ L t x trivial)
    (h' : b • germ M u x trivial = germ M v x trivial) :
    (a * b) • germ (tensor L M) (tensorSection s u) x trivial =
      germ (tensor L M) (tensorSection t v) x trivial := by
  obtain ⟨W,hw,hW⟩ := scalar_witness h
  obtain ⟨Z,hz,hZ⟩ := scalar_witness h'
  let V := W ⊓ Z
  have hv : x ∈ V := ⟨hw,hz⟩
  let i : V ⟶ ⊤ := homOfLE le_top
  obtain ⟨r,rfl,hr⟩ := hW V hv (homOfLE inf_le_left) i
  obtain ⟨q,rfl,hq⟩ := hZ V hv (homOfLE inf_le_right) i
  let P := prodPre (presheaf L) (presheaf M)
  rw [tensor_germ s u V hv i,tensor_germ t v V hv i,hr,hq,← map_mul]
  erw [TensorProduct.smul_tmul_smul r q (L.presheaf.map i.op s) (M.presheaf.map i.op u)]
  let w : P.obj (op V) := L.presheaf.map i.op s ⊗ₜ[Γ(X,V)] M.presheaf.map i.op u
  exact (onStalk_smul P _ _).symm.trans (congrArg (onStalk P x) (P.germ_smul x V hv (r*q) w).symm)

end Fibre

theorem Ratio.tensor {x : sp Ω ⟶ X} {s t : Γ(L,⊤)} {u v : Γ(M,⊤)} {w z : Ω}
    (h : Ratio x s t w) (h' : Ratio x u v z) :
    Ratio x (tensorSection s u) (tensorSection t v) (w*z) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := h'
  exact ⟨a*b,tensor_scalar ha hb,map_mul _ _ _⟩

end RPH.ModelHeight
