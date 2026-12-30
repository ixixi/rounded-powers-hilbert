module

public import RPH.LogAll
public import RPH.ModelHeightRational

@[expose] public section


/-! A rational frame with prescribed nonzero generic value. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.Projection RPH.ModelHeight RPH.Laurent RPH.Series RPH.ModelHeight.Fibre
open RPH.ModelHeight.Cover
namespace RPH.LogForm
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    {H : V.X.Modules} (d : Metric V.π H)
    {σ : V.X.functionField ≃+* Ω} (hσ : Compatible V σ)

include hσ in
theorem eval_bijective : Function.Bijective (evalAt V.fieldPoint) := by
  suffices aux : ∀ (y : V.X), y = genericPoint V.X → ∀ (u : O y →+* Ω),
      (∀ (U : V.X.Opens) [Nonempty U] (h : y ∈ U) (r : Γ(V.X,U)),
        σ (V.X.germToFunctionField U r) = scalar u U h r) →
      Function.Bijective u from aux _ (Dimension.chart_generic V.i V.ι V.inj) _ hσ
  rintro _ rfl u hu
  suffices u = σ.toRingHom by rw [this]; exact σ.bijective
  apply RingHom.ext
  intro t
  obtain ⟨U,hU,r,rfl⟩ := V.X.presheaf.exists_germ_eq t
  have : Nonempty U := ⟨⟨_,hU⟩⟩
  exact (hu U hU r).symm

include hσ in
theorem frame_of_value (setup : Setup) (hh : IsLine H) {r : Ω} (hr : r ≠ 0) :
    ∃ R : RationalFrame (V := V) (H := H), R.generic d = r := by
  obtain ⟨U,hU,t,ht⟩ := (setup.line V.X).frame H hh (supp V.fieldPoint)
  let A : RationalFrame (V := V) (H := H) := ⟨U,hU,t,ht⟩
  have hn : A.generic d ≠ 0 := ((setup.fibre d.b V.fieldPoint).unit t hU (ht _ _)).ne_zero
  obtain ⟨a,ha⟩ := (eval_bijective hσ).2 (r / A.generic d)
  obtain ⟨W,hWU,hW,b,rfl⟩ := V.X.presheaf.exists_le_germ_eq a hU
  have hb : IsUnit (V.X.presheaf.germ W _ hW b) := by
    apply isUnit_of_map_unit (Scheme.stalkClosedPointTo V.fieldPoint).hom
    exact isUnit_iff_ne_zero.mpr (ha.symm ▸ div_ne_zero hr hn)
  let Z := V.X.basicOpen b
  have hZ : supp V.fieldPoint ∈ Z := (V.X.mem_basicOpen b _ hW).mpr hb
  let i : Z ⟶ W := homOfLE (V.X.basicOpen_le b)
  let j : Z ⟶ U := homOfLE (i.le.trans hWU)
  let s : Γ(H,Z) := V.X.presheaf.map i.op b • H.presheaf.map j.op t
  have he (x : V.X) (h : x ∈ Z) :
      germ H s x h = V.X.presheaf.germ W x (i.le h) b • germ H t x (j.le h) := by
    apply ((presheaf H).germ_smul x Z h _ _).trans
    erw [V.X.presheaf.germ_res_apply,H.presheaf.germ_res_apply]
    rfl
  refine ⟨⟨Z,hZ,s,?_⟩,?_⟩
  · intro x h
    rw [Generates,he,Submodule.span_singleton_smul_eq ((V.X.mem_basicOpen b x (i.le h)).mp h)]
    exact ht _ _
  change evalAt V.fieldPoint (d.b _ (germ H s _ hZ)) = _
  rw [he,map_smul,smul_eq_mul,map_mul,ha]
  exact div_mul_cancel₀ _ hn

end RPH.LogForm
