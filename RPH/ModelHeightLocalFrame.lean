module

public import RPH.ModelHeightSelected

@[expose] public section


/-! Arithmetic generators give local frames with regular coefficients
and a normalized coefficient equal to one. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.Projection RPH.Laurent RPH.Series RPH.ModelHeight.Fibre
open scoped Classical
namespace RPH.ModelHeight.Cover
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper Family.ft
variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K}
    {P : Split (f.W c) p l} [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω}
    (V : Cover f P ρ η) (M : Arithmetic V.π) (F : Family (V.i ≫ M.j) V.ι)
    (U : V.X.Opens) (φ : Γ(V.X,U) →+* Ω)
local notation "valOf" => OAI.NumberTheory.Vojta.value

structure Coefficients where
  j : F.I
  gen : ∀ y ∈ U, Generates (pb M.j F.H) (V.fromFamily M F j) y trivial
  coeff : F.I → Γ(V.X,U)
  one : coeff j = 1
  eq : ∀ i y (hy : y ∈ U), V.X.presheaf.germ U y hy (coeff i) •
    germ (pb M.j F.H) (V.fromFamily M F j) y trivial =
      germ (pb M.j F.H) (V.fromFamily M F i) y trivial
  ratio : ∀ i, φ (coeff i) = φ (coeff F.k) * F.w i

theorem coefficients (setup : Setup) (h : supp V.fieldPoint ∈ U)
    (hφ : φ = scalar (evalAt V.fieldPoint) U h)
    (j : F.I) (hj : ∀ y ∈ U, Generates (pb M.j F.H) (V.fromFamily M F j) y trivial) :
    Nonempty (V.Coefficients M F U φ) := by
  let H := pb M.j F.H
  let s := V.fromFamily M F
  obtain ⟨b⟩ := (setup.line _).coords _ ((setup.line _).pull M.j _ F.line)
  let r : U ⟶ ⊤ := homOfLE le_top
  let t := H.presheaf.map r.op (s j)
  have he (y) (hy : y ∈ U) : germ H t y hy = germ H (s j) y trivial :=
    H.presheaf.germ_res_apply r y hy (s j)
  have hg (y) (hy : y ∈ U) : Generates H t y hy := by
    rw [Generates,he]
    exact hj _ hy
  choose a ha using fun i => regular_ratio b t hg (s i)
  have heq (i y) (hy : y ∈ U) : V.X.presheaf.germ U y hy (a i) • germ H (s j) y trivial =
      germ H (s i) y trivial := by
    rw [← he y hy]
    exact ha i y hy
  have h₁ : a j = 1 := by
    apply TopCat.Presheaf.section_ext V.X.sheaf
    intro y hy
    apply Fibre.scalar_unique b t y hy (hg _ _)
    erw [map_one]
    exact (ha j y hy).trans ((he y hy).symm.trans (one_smul (O y) _).symm)
  let v i := valOf b (s i) V.fieldPoint trivial
  have hnj : v j ≠ 0 := ((setup.fibre b V.fieldPoint).unit (s j) trivial (hj _ h)).ne_zero
  have hv (i : F.I) : φ (a i) * v j = v i := by
    rw [hφ]
    change _ = evalAt V.fieldPoint (b _ (germ H (s i) _ trivial))
    rw [← heq _ _ h,map_smul,smul_eq_mul,map_mul]
    rfl
  refine ⟨⟨j,hj,a,h₁,heq,?_⟩⟩
  intro i
  have ht : Generates H (s F.k) (supp V.fieldPoint) trivial :=
    pull_generator (Iso.refl H) (F.s F.k) _ trivial (F.frame _)
  have hk : v F.k ≠ 0 := ((setup.fibre b V.fieldPoint).unit (s F.k) trivial ht).ne_zero
  have hw (i) : v i = F.w i * v F.k := by
    have hr : Ratio (V.fieldPoint ≫ M.j) (F.s F.k) (F.s i) (F.w i) := by
      rw [fieldPoint,Category.assoc]
      exact F.ratio i
    exact (div_eq_iff hk).mp ((hr.inverse (Iso.refl H)).value ht setup b)
  apply mul_right_cancel₀ hnj
  rw [hv,hw i,mul_right_comm,hv,mul_comm]

end RPH.ModelHeight.Cover
