module

public import RPH.LogReduction

@[expose] public section


/-! Read the finite and reciprocal projective coordinates directly in
the common function field, then pass them to the actual stalks. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.Projection RPH.ModelHeight RPH.Laurent RPH.ModelHeight.Fibre RPH.ProjectiveLine
namespace RPH.LogForm
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]

theorem composite_value {X Y : Scheme.{0}} (y : sp Ω ⟶ X) (q : X ⟶ Y)
    {p : sp Ω ⟶ Y} (U : Y.Opens) (s : Γ(Y,U)) {z : Ω}
    (e : y ≫ q = p) (h : ∃ h : supp p ∈ U, scalar (evalAt p) U h s = z) :
    ∃ h : q (supp y) ∈ U, scalar (evalAt y) (q ⁻¹ᵁ U) h (q.app U s) = z := by
  subst p
  obtain ⟨h,he⟩ := h
  refine ⟨h,?_⟩
  change Scheme.stalkClosedPointTo (y ≫ q) (Y.presheaf.germ _ _ h s) = _ at he
  rw [Scheme.stalkClosedPointTo_comp] at he
  exact (congrArg (evalAt y) (q.germ_stalkMap_apply U (supp y) h s)).symm.trans he

theorem composite_inverse {X Y : Scheme.{0}} (y : sp Ω ⟶ X) (q : X ⟶ Y)
    (U W : Y.Opens) (s : Γ(Y,U)) (t : Γ(Y,W))
    (hu : q (supp y) ∈ U) (hw : q (supp y) ∈ W)
    (h : Y.presheaf.germ U _ hu s * Y.presheaf.germ W _ hw t = 1) :
    scalar (evalAt y) (q ⁻¹ᵁ U) hu (q.app U s) *
      scalar (evalAt y) (q ⁻¹ᵁ W) hw (q.app W t) = 1 := by
  have h' := congrArg (evalAt y) (congrArg (q.stalkMap (supp y)) h)
  rw [map_mul,map_one,map_mul,map_one] at h'
  exact (congrArg₂ (· * ·) (congrArg (evalAt y) (q.germ_stalkMap_apply U (supp y) hu s))
    (congrArg (evalAt y) (q.germ_stalkMap_apply W (supp y) hw t))).symm.trans h'

theorem coordinate_value (r : Ω) :
    let y := atValue r ≫ RPH.ProjectiveLine.chart
    ∃ h : supp y ∈ openZero, scalar (evalAt y) openZero h coordZero = r := by
  let g := Polynomial.eval₂RingHom (Int.castRingHom Ω) r
  obtain ⟨h,he⟩ := coord_chart (supp (atValue r))
  refine ⟨h,?_⟩
  change Scheme.stalkClosedPointTo (atValue r ≫ RPH.ProjectiveLine.chart)
    (line.presheaf.germ openZero _ h coordZero) = r
  rw [Scheme.stalkClosedPointTo_comp]
  erw [ConcreteCategory.comp_apply,he]
  have h₀ := Scheme.germ_stalkClosedPointTo_Spec (CommRingCat.ofHom g)
  have he' := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (show (Scheme.ΓSpecIso (.of (Polynomial ℤ))).inv ≫
      (sp (Polynomial ℤ)).presheaf.germ ⊤ _ trivial ≫
        Scheme.stalkClosedPointTo (atValue r) = CommRingCat.ofHom g from by
      erw [h₀,Iso.inv_hom_id_assoc])) Polynomial.X
  exact he'.trans (by simp [g])

variable {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    (σ : V.X.functionField ≃+* Ω) (hσ : Compatible V σ)
    (q : V.X ⟶ line) (r : V.R) (hq : V.i ≫ q = atValue r ≫ RPH.ProjectiveLine.chart)
include hq

theorem generic_coordinate :
    ∃ h : q (supp V.fieldPoint) ∈ openZero,
      scalar (evalAt V.fieldPoint) (q ⁻¹ᵁ openZero) h (q.app openZero coordZero) = V.ι r := by
  have he : V.fieldPoint ≫ q = atValue (V.ι r) ≫ RPH.ProjectiveLine.chart := by
    rw [Cover.fieldPoint,Category.assoc,hq,← Category.assoc]
    exact congrArg (· ≫ RPH.ProjectiveLine.chart) (atValue_map V.ι r)
  exact composite_value V.fieldPoint q openZero coordZero he (coordinate_value _)

include hσ
theorem finite_coordinate (y : V.X) (hy : q y ∈ openZero) :
    V.ι r ∈ (fromStalk σ y).range := by
  obtain ⟨h,he⟩ := generic_coordinate q r hq
  have : Nonempty (q ⁻¹ᵁ openZero) := ⟨⟨y,hy⟩⟩
  refine ⟨V.X.presheaf.germ (q ⁻¹ᵁ openZero) y hy (q.app openZero coordZero),?_⟩
  rw [fromStalk_germ σ hy]
  exact (hσ _ h _).trans he

theorem reciprocal_coordinate (y : V.X) (hy : q y ∈ openOne) :
    ∃ h : O y, fromStalk σ y h * V.ι r = 1 := by
  obtain ⟨h,he⟩ := generic_coordinate q r hq
  have : Nonempty (q ⁻¹ᵁ openOne) := ⟨⟨y,hy⟩⟩
  have hg : supp V.fieldPoint ∈ q ⁻¹ᵁ openOne := by
    rw [Dimension.chart_generic V.i V.ι V.inj]
    exact ((genericPoint_spec V.X).mem_open_set_iff (q ⁻¹ᵁ openOne).isOpen).mpr ⟨y,trivial,hy⟩
  refine ⟨V.X.presheaf.germ (q ⁻¹ᵁ openOne) y hy (q.app openOne coordOne),?_⟩
  rw [fromStalk_germ σ hy,← he,mul_comm]
  have eq : inField σ (q ⁻¹ᵁ openOne) = scalar (evalAt V.fieldPoint) _ hg :=
    RingHom.ext (hσ _ hg)
  rw [eq]
  exact composite_inverse V.fieldPoint q openZero openOne coordZero coordOne h hg
    (coord_inverse _ h hg)

theorem two_coordinates (y : V.X) :
    V.ι r ∈ (fromStalk σ y).range ∨ ∃ h : O y, fromStalk σ y h * V.ι r = 1 :=
  (cover_coordinates (q y)).imp (finite_coordinate σ hσ q r hq y)
    (reciprocal_coordinate σ hσ q r hq y)

end RPH.LogForm
