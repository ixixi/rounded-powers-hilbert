module

public import RPH.HeightBigCover

@[expose] public section


/-! Identify the function field of the resolved graph with the field
of the original extension. This comparison is used on every chart. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.Projection RPH.ModelHeight RPH.Laurent RPH.ModelHeight.Fibre
namespace RPH.LogForm
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} (V : Cover f P ρ η)

theorem eval_chart (r : V.R) : V.ι r ∈ (evalAt V.fieldPoint).range := by
  let y := spMap V.ι
  let x := supp y
  let R := CommRingCat.of V.R
  let σ := (Scheme.ΓSpecIso R).inv ≫ (sp V.R).presheaf.germ ⊤ x trivial
  have h : σ ≫ inv (V.i.stalkMap x) ≫ Scheme.stalkClosedPointTo V.fieldPoint =
      CommRingCat.ofHom V.ι := by
    erw [Scheme.stalkClosedPointTo_comp]
    erw [IsIso.inv_hom_id_assoc]
    unfold σ
    erw [Category.assoc,Scheme.germ_stalkClosedPointTo_Spec,Iso.inv_hom_id_assoc]
  refine ⟨inv (V.i.stalkMap x) (σ r),?_⟩
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) r

theorem field_identification :
    ∃ e : V.X.functionField ≃+* Ω, ∀ (U : V.X.Opens) [Nonempty U]
      (h : supp V.fieldPoint ∈ U) (r : Γ(V.X,U)),
      e (V.X.germToFunctionField U r) = scalar (evalAt V.fieldPoint) U h r := by
  suffices aux : ∀ (x : V.X), x = genericPoint V.X → ∀ (g : O x →+* Ω),
      (∀ r, V.ι r ∈ g.range) →
      ∃ e : V.X.functionField ≃+* Ω, ∀ (U : V.X.Opens) [Nonempty U]
        (h : x ∈ U) (r : Γ(V.X,U)),
        e (V.X.germToFunctionField U r) = scalar g U h r from
    aux _ (Dimension.chart_generic V.i V.ι V.inj) _ (eval_chart V)
  rintro _ rfl g hg
  let _ : Field (O (genericPoint V.X)) := inferInstanceAs (Field V.X.functionField)
  have hs : Function.Surjective g := by
    intro z
    obtain ⟨r,s,_,he⟩ := V.field z
    obtain ⟨u,hu⟩ := hg r
    obtain ⟨v,hv⟩ := hg s
    exact ⟨u/v, by rw [map_div₀,hu,hv,he]⟩
  exact ⟨RingEquiv.ofBijective g ⟨g.injective,hs⟩,fun _ _ _ _ => rfl⟩

end RPH.LogForm
