module

public import RPH.LogAffine
public import RPH.LogBase

@[expose] public section


/-! The open-set hypotheses needed in the divisor argument follow from
a choice of local frames on the integral scheme. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.Projection RPH.ModelHeight RPH.Laurent RPH.ModelHeight.Fibre
namespace RPH.LogForm
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
variable {K E Ω α : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    [Algebra K E] [Algebra E Ω] [Algebra K Ω]
    (σ : V.X.functionField ≃+* Ω) (U : V.X.Opens) [Nonempty U]

theorem open_equations (F : ∀ y, LocalData V y)
    (hc : ∀ y, (F y).embed = fromStalk σ y) (ha : IsAffineOpen U)
    (e : Ω) (d : Γ(V.X,U))
    (he : ∀ y ∈ U, ∃ u : (O y)ˣ, e = (F y).zeroEquation * (F y).embed u)
    (hd : ∀ y (hy : y ∈ U), idealAt V.D y = Ideal.span {V.X.presheaf.germ U y hy d}) :
    let _ := (inField σ U).toAlgebra
    ∀ r : Ideal Γ(V.X,U), r.IsPrime →
      ∃ y, SameEquation F e r y ∧ BoundaryEquation F d y := by
  let _ := (inField σ U).toAlgebra
  suffices aux : ∀ y : U, SameEquation F e (ha.primeIdealOf y).asIdeal y.val ∧
      BoundaryEquation F d y.val by
    intro _ r hr
    let z : Spec Γ(V.X,U) := ⟨r,hr⟩
    let y := ha.isoSpec.inv z
    have hy : ha.primeIdealOf y = z := by
      change ha.isoSpec.hom (ha.isoSpec.inv z) = _
      rw [← Scheme.Hom.comp_apply,Iso.inv_hom_id]
      rfl
    have h := aux y
    rw [hy] at h
    exact ⟨y.val,h⟩
  intro y
  obtain ⟨u,hu⟩ := he y.val y.property
  have h (z : Γ(V.X,U)) :
      (F y.val).embed (V.X.presheaf.germ U y.val y.property z) = inField σ U z := by
    rw [hc,fromStalk_germ]
  refine ⟨⟨(V.X.presheaf.germ U y.val y.property).hom,u,h,stalk_prime ha y,?_,hu⟩,
    ⟨_,hd _ y.property,h d⟩⟩
  rw [hc]
  exact stalk_fraction σ ha y

def constants (V : Cover f P ρ η) (U : V.X.Opens) : K →+* Γ(V.X,U) :=
  (V.X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.comp
    (V.π.appTop.hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom)

variable [IsScalarTower E (RingOf E f.s l) Ω] [IsScalarTower K E Ω]
    (hρ : ρ = algebraMap K E)

include hρ in
omit [Nonempty U] in
theorem constants_at_field (h : supp V.fieldPoint ∈ U) (c : K) :
    scalar (evalAt V.fieldPoint) U h (constants V U c) =
      algebraMap E Ω (algebraMap K E c) := by
  have hc : V.ι.comp (algebraMap K V.R) = algebraMap K Ω := by
    ext a
    rw [RingHom.comp_apply,V.hc,hρ,RingHom.comp_apply,
      ← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]
  have hy : V.fieldPoint ≫ V.π = spMap (algebraMap K Ω) := by
    rw [Cover.fieldPoint,Category.assoc,V.hi,spMap,spMap,← Spec.map_comp,
      ← CommRingCat.ofHom_comp,hc]
  let i : U ⟶ ⊤ := homOfLE le_top
  change evalAt V.fieldPoint (V.X.presheaf.germ U _ h
    (V.X.presheaf.map i.op (V.π.appTop ((Scheme.ΓSpecIso (.of K)).inv c)))) = _
  rw [V.X.presheaf.germ_res_apply,← IsScalarTower.algebraMap_apply]
  exact evalAt_const V.fieldPoint hy c

include hρ in
theorem open_denominators [Fintype α] {x : α → E} (B : BaseSections V x)
    (hx : IntermediateField.adjoin K (Set.range x) = ⊤)
    (hσ : ∀ (U : V.X.Opens) [Nonempty U] (h : supp V.fieldPoint ∈ U) (r : Γ(V.X,U)),
      σ (V.X.germToFunctionField U r) = scalar (evalAt V.fieldPoint) U h r)
    (a : Γ(B.H,U)) (ha : ∀ y hy, Generates B.H a y hy) :
    let _ := (inField σ U).toAlgebra
    ∃ u v : α → Γ(V.X,U), Denominators Ω E (BaseForm.localValue (x := x) (constants V U) u v) ∧
      ∀ b : BaseForm K x, inField σ U (BaseForm.localValue (constants V U) u v b) ≠ 0 := by
  have h : supp V.fieldPoint ∈ U := by
    rw [Dimension.chart_generic V.i V.ι V.inj]
    exact ((genericPoint_spec V.X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
  have he : inField σ U = scalar (evalAt V.fieldPoint) U h := RingHom.ext (hσ U h)
  rw [he]
  exact equations_from_base V x B hx U h a ha (constants V U) (constants_at_field U hρ h)

end RPH.LogForm
