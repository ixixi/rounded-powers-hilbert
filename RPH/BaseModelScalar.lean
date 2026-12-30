module

public import RPH.BaseModelField
public import RPH.LogBranch

@[expose] public section


/-! Pullback of a regular function on a nonempty base open agrees
with the inclusion of parameter functions in the covering field. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.Projection RPH.GenericLaurent RPH.Laurent RPH.Series RPH.ModelHeight.Fibre
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Base.ring Base.alg Base.ft Base.dom Base.integral Base.op
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral Cover.op

variable {E Ω : Type} [Field E] [Field Ω] {X Y : Scheme.{0}}

theorem eval_proj (p : sp Ω ⟶ X) (g : X ⟶ Y) (U : Y.Opens)
    (h : supp (p ≫ g) ∈ U) (r : Γ(Y,U)) :
    scalar (evalAt p) (g ⁻¹ᵁ U) h (g.app U r) =
    scalar (evalAt (p ≫ g)) U h r := by
  have he : Y.presheaf.germ U _ h ≫ Scheme.stalkClosedPointTo (p ≫ g) =
      g.app U ≫ X.presheaf.germ _ _ h ≫ Scheme.stalkClosedPointTo p := by
    rw [Scheme.stalkClosedPointTo_comp]
    erw [Scheme.Hom.germ_stalkMap_assoc]
    rfl
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he.symm) r

theorem eval_affine_field (κ : E →+* Ω) (U : (sp E).Opens)
    (h : supp (spMap κ) ∈ U) (h' : supp (𝟙 (sp E)) ∈ U) (r : Γ(sp E,U)) :
    scalar (evalAt (spMap κ)) U h r = κ (scalar (evalAt (𝟙 (sp E))) U h' r) := by
  have he : U = ⊤ := eq_top_iff.mpr (fun z _ => (Subsingleton.elim z (supp (spMap κ))).symm ▸ h)
  subst U
  have h₁ := Scheme.germ_stalkClosedPointTo_Spec (CommRingCat.ofHom κ)
  have h₂ := Scheme.germ_stalkClosedPointTo_Spec (𝟙 (CommRingCat.of E))
  rw [Spec.map_id,Category.comp_id] at h₂
  rw [← h₂] at h₁
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h₁) r

theorem eval_same_point {p q : sp Ω ⟶ X} (hp : p = q)
    {U : X.Opens} (h : supp p ∈ U) (h' : supp q ∈ U) (r : Γ(X,U)) :
    scalar (evalAt p) U h r = scalar (evalAt q) U h' r := by
  subst q
  rfl

theorem eval_change_field (κ : E →+* Ω) (p : sp E ⟶ X) (U : X.Opens)
    (h : supp (spMap κ ≫ p) ∈ U) (h' : supp p ∈ U) (r : Γ(X,U)) :
    scalar (evalAt (spMap κ ≫ p)) U h r = κ (scalar (evalAt p) U h' r) := by
  have hi : supp (𝟙 (sp E) ≫ p) ∈ U := by rwa [Category.id_comp]
  have hg := eval_proj (𝟙 (sp E)) p U hi r
  rw [← eval_proj,eval_affine_field κ _ h hi,hg]
  exact congrArg κ (eval_same_point (Category.id_comp p) hi h' r)

variable {K I : Type} [Field K] [NumberField K] {k p l c : ℕ} {a : ℕ → Fin k → ℝ}
    {f : LocalFrame a K} {P : Split (f.W c) p l} [Algebra (RingOf E f.s l) Ω]
    {ρ : K →+* E} {η : Ω} {x : I → E} {V : Cover f P ρ η} {B : Base ρ x}
    (τ : OverBase V B)
local notation "κ₀" => RingHom.comp (algebraMap (RingOf E f.s l) Ω)
  (algebraMap E (RingOf E f.s l))

theorem OverBase.scalar_proj (U : B.X.Opens) [Nonempty U] (r : Γ(B.X,U))
    (h : supp V.fieldPoint ∈ τ.proj ⁻¹ᵁ U) :
    scalar (evalAt V.fieldPoint) (τ.proj ⁻¹ᵁ U) h (τ.proj.app U r) =
    κ₀ (scalar (evalAt B.fieldPoint) U (B.field_mem U) r) := by
  have h' : supp (V.fieldPoint ≫ τ.proj) ∈ U := h
  rw [eval_proj V.fieldPoint τ.proj U h']
  have hz : supp (spMap κ₀ ≫ B.fieldPoint) ∈ U := τ.fieldPoint_proj ▸ h'
  exact (eval_same_point τ.fieldPoint_proj h' hz r).trans
    (eval_change_field κ₀ B.fieldPoint U hz (B.field_mem U) r)

end RPH.ModelHeight
