module

public import RPH.BaseModelMap
public import RPH.LogField

@[expose] public section


/-! Evaluation at the parameter generic point identifies the field of
rational functions on the base with E. The projection induces the
prescribed inclusion at the level of field-valued points. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.Projection RPH.GenericLaurent RPH.Laurent RPH.Series RPH.ModelHeight.Fibre
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Base.ring Base.alg Base.ft Base.dom Base.integral Base.op
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral Cover.op

variable {K E Ω I : Type} [Field K] [Field E] [Field Ω] {ρ : K →+* E} {x : I → E}

namespace Base
variable (B : Base ρ x)

abbrev fieldPoint := spMap B.ι ≫ B.i

theorem fieldPoint_over : B.fieldPoint ≫ B.π = spMap ρ := by
  rw [fieldPoint,Category.assoc,B.hi,spMap,spMap,← Spec.map_comp,← CommRingCat.ofHom_comp,
    show B.ι.comp (algebraMap K B.R) = ρ from RingHom.ext B.hc]

theorem generic : supp B.fieldPoint = genericPoint B.X :=
  Dimension.chart_generic B.i B.ι B.inj

theorem field_mem (U : B.X.Opens) [h : Nonempty U] : supp B.fieldPoint ∈ U := by
  rw [B.generic]
  exact ((genericPoint_spec B.X).mem_open_set_iff U.isOpen).mpr (by simpa using h)

def Compatible (σ : B.X.functionField ≃+* E) : Prop :=
  ∀ (U : B.X.Opens) [Nonempty U] (h : supp B.fieldPoint ∈ U) (r : Γ(B.X,U)),
    σ (B.X.germToFunctionField U r) = scalar (evalAt B.fieldPoint) U h r

theorem eval_chart (r : B.R) : B.ι r ∈ (evalAt B.fieldPoint).range := by
  let y := spMap B.ι
  let z := supp y
  let R := CommRingCat.of B.R
  let σ := (Scheme.ΓSpecIso R).inv ≫ (sp B.R).presheaf.germ ⊤ z trivial
  have h : σ ≫ inv (B.i.stalkMap z) ≫ Scheme.stalkClosedPointTo B.fieldPoint =
      CommRingCat.ofHom B.ι := by
    erw [Scheme.stalkClosedPointTo_comp]
    erw [IsIso.inv_hom_id_assoc]
    unfold σ
    erw [Category.assoc,Scheme.germ_stalkClosedPointTo_Spec,Iso.inv_hom_id_assoc]
  refine ⟨inv (B.i.stalkMap z) (σ r),?_⟩
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) r

theorem field_identification : ∃ e : B.X.functionField ≃+* E, B.Compatible e := by
  suffices aux : ∀ (z : B.X), z = genericPoint B.X → ∀ (g : O z →+* E),
      (∀ r, B.ι r ∈ g.range) →
      ∃ e : B.X.functionField ≃+* E, ∀ (U : B.X.Opens) [Nonempty U]
        (h : z ∈ U) (r : Γ(B.X,U)),
        e (B.X.germToFunctionField U r) = scalar g U h r from
    aux _ B.generic _ B.eval_chart
  rintro _ rfl g hg
  let _ : Field (O (genericPoint B.X)) := inferInstanceAs (Field B.X.functionField)
  have hs : Function.Surjective g := by
    intro z
    obtain ⟨r,s,_,he⟩ := B.field z
    obtain ⟨u,hu⟩ := hg r
    obtain ⟨v,hv⟩ := hg s
    exact ⟨u/v, by rw [map_div₀,hu,hv,he]⟩
  exact ⟨RingEquiv.ofBijective g ⟨g.injective,hs⟩,fun _ _ _ _ => rfl⟩

end Base

variable [NumberField K] {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {η : Ω} {V : Cover f P ρ η} {B : Base ρ x} (τ : OverBase V B)
local notation "κ₀" => RingHom.comp (algebraMap (RingOf E f.s l) Ω)
  (algebraMap E (RingOf E f.s l))

theorem OverBase.fieldPoint_proj : V.fieldPoint ≫ τ.proj = spMap κ₀ ≫ B.fieldPoint := by
  have he : V.ι.comp τ.map.toRingHom = (κ₀).comp B.ι := RingHom.ext τ.comm
  rw [Cover.fieldPoint,Category.assoc,τ.restrict,Base.fieldPoint,← Category.assoc,
    ← Category.assoc (spMap κ₀),spMap,spMap,spMap,spMap,← Spec.map_comp,
    ← Spec.map_comp,← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp,he]

end RPH.ModelHeight
