module

public import RPH.ModelHeightPoleChart

@[expose] public section


/-! Arithmetic frame coefficients and equations on smaller affine opens. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.ModelHeight RPH.ModelHeight.Fibre RPH.Projection RPH.Laurent RPH.LogForm
open RPH.DivisorOrder RPH.Series
open scoped Classical
namespace RPH.ModelHeight.Cover
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper Family.ft
variable {K E Ω α : Type} [Field K] [NumberField K] [Field E] [Field Ω] [Fintype α]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    [Algebra K E] [Algebra E Ω] [Algebra K Ω]
    {M : Arithmetic V.π} {F : Family (V.i ≫ M.j) V.ι}
    {L : ∀ y, LocalData V y} {σ : V.X.functionField ≃+* Ω}

attribute [local instance] PoleChart.inhabited

variable {U W : V.X.Opens} [Nonempty U] [Nonempty W]

omit [Algebra K E] [Algebra E Ω] [Algebra K Ω] in
theorem field_restrict (σ : V.X.functionField ≃+* Ω) (j : U ⟶ W) (a : Γ(V.X,W)) :
    inField σ U (V.X.presheaf.map j.op a) = inField σ W a := by
  have h := field_mem U
  rw [← fromStalk_germ σ h,V.X.presheaf.germ_res_apply,fromStalk_germ]

def Coefficients.restrict (B : V.Coefficients M F W (inField σ W))
    (j : U ⟶ W) : V.Coefficients M F U (inField σ U) where
  j := B.j
  gen y hy := B.gen y (j.le hy)
  coeff i := V.X.presheaf.map j.op (B.coeff i)
  one := by rw [B.one,map_one]
  eq := by
    intro i y hy
    rw [V.X.presheaf.germ_res_apply]
    exact B.eq _ _ _
  ratio := by
    intro i
    rw [field_restrict σ,field_restrict σ]
    exact B.ratio i

def PoleChart.restrict (P : PoleChart M F L σ) (j : U ⟶ P.U) (ha : IsAffineOpen U) :
    PoleChart M F L σ where
  U := U
  affine := ha
  e := P.e
  δ := V.X.presheaf.map j.op P.δ
  he y hy := P.he _ (j.le hy)
  hd := by
    intro y hy
    rw [V.X.presheaf.germ_res_apply]
    exact P.hd _ _
  B := P.B.restrict j

theorem PoleChart.restrict_base (P : PoleChart M F L σ) (j : U ⟶ P.U) (ha : IsAffineOpen U)
    {x : α → E} (u : α → F.I) (b : BaseForm K x) :
    (P.restrict j ha).base u b = V.X.presheaf.map j.op (P.base u b) := by
  have hc (c : K) : constants V U c = V.X.presheaf.map j.op (constants V P.U c) := by
    let i : P.U ⟶ ⊤ := homOfLE le_top
    change V.X.presheaf.map (j ≫ i).op _ =
      V.X.presheaf.map j.op (V.X.presheaf.map i.op _)
    rw [op_comp,Functor.map_comp]
    rfl
  change BaseForm.localValue (constants V U)
    (fun i => V.X.presheaf.map j.op (P.B.coeff (u i)))
    (fun _ => V.X.presheaf.map j.op (P.B.coeff F.k)) b = _
  simp only [base,BaseForm.localValue,BaseForm.homogenize,Function.comp_apply,
    map_sum,map_mul,map_prod,map_pow,hc]

end RPH.ModelHeight.Cover
