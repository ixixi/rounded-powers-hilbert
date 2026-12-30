module

public import RPH.ModelHeightCorrection

@[expose] public section

/-! The finite equation of an arithmetic generator is bounded by its
regular coefficient in any frame from the generating family. -/

noncomputable section
open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta MvPolynomial
open RPH.Projection RPH.Laurent RPH.Series RPH.ModelHeight.Fibre
open scoped Classical
namespace RPH.ModelHeight.Cover
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper Family.ft
variable {K E Ω α : Type} [Field K] [NumberField K] [Field E] [Field Ω] [Fintype α]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K}
    {P : Split (f.W c) p l} [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω}
    (V : Cover f P ρ η) (M : Arithmetic V.π) (F : Family (V.i ≫ M.j) V.ι)
local notation "κ₀" => RingHom.comp (algebraMap (RingOf E f.s l) Ω)
  (algebraMap E (RingOf E f.s l))
local notation "valOf" => OAI.NumberTheory.Vojta.value

def IntegralFamily (d : Metric V.π (pb M.j F.H)) : Prop :=
  ∀ (x : Pt V.π K) (i : F.I) (v : FinitePlace K) (r : K),
    d.Equation x (valOf d.b (V.fromFamily M F i) x.val trivial) v r → v r ≤ 1

theorem coefficient_bound (d : Metric V.π (pb M.j F.H)) (hd : V.IntegralFamily M F d)
    (U : V.X.Opens) (φ : Γ(V.X,U) →+* Ω) (A : V.Coefficients M F U φ)
    (x : Pt V.π K) (hx : supp x.val ∈ U) (i : F.I) (v : FinitePlace K) {r : K}
    (hr : d.Equation x (valOf d.b (V.fromFamily M F i) x.val trivial) v r) :
    v r ≤ v (scalar (evalAt x.val) U hx (A.coeff i)) := by
  obtain ⟨y,hy,W,hW,t,ht,h,rfl⟩ := hr
  let b := valOf d.b (restrictSection d.m t) x.val h
  let a := fun j => valOf d.b (V.fromFamily M F j) x.val trivial
  have ha : a i = scalar (evalAt x.val) U hx (A.coeff i) * a A.j := by
    change evalAt x.val (d.b _ (germ _ (V.fromFamily M F i) _ trivial)) = _
    rw [← A.eq i _ hx,map_smul,smul_eq_mul,map_mul]
    rfl
  have hb := hd x A.j v (a A.j / b) ⟨y,hy,W,hW,t,ht,h,rfl⟩
  change v (a i / b) ≤ _
  rw [ha,mul_div_assoc,map_mul]
  exact mul_le_of_le_one_right (v.val.nonneg _) hb

set_option maxHeartbeats 900000 in
theorem selected_integral (setup : Setup) (hw : F.Over κ₀) (j : F.I) (hj : F.w j ≠ 0) :
    ∃ d : Metric V.π (pb M.j F.H),
      V.IntegralNear d κ₀ ∧ V.Controlled d (V.fromFamily M F j) ∧
        V.IntegralFamily M F d := by
  have hH := (setup.line _).pull M.j F.H F.line
  obtain ⟨b⟩ := (setup.line _).coords _ hH
  obtain ⟨m⟩ := ((setup.arithmetic V.π).weil _ hH).hermitian b
  let d₀ : Metric V.π (pb M.j F.H) := ⟨M.model F.H F.line,b,m⟩
  have : Nonempty F.I := ⟨F.k⟩
  let hgen := d₀.generic_generation F.s F.gen
  let d := d₀.normalized F.s setup hgen (d₀.regular_ratios F.s)
  have hlow : d.lower F.s 1 := d₀.normalized_lower F.s setup hgen (d₀.regular_ratios F.s)
  have ht : Generates _ (V.fromFamily M F F.k) (supp V.fieldPoint) trivial :=
    pull_generator d.m.ident (F.s F.k) _ trivial (F.frame _)
  have h₀ := ((setup.fibre d.b V.fieldPoint).unit _ _ ht).ne_zero
  have he (i) : valOf d.b (V.fromFamily M F i) V.fieldPoint trivial /
      valOf d.b (V.fromFamily M F F.k) V.fieldPoint trivial = F.w i := by
    have hr : Ratio (V.fieldPoint ≫ M.j) (F.s F.k) (F.s i) (F.w i) := by
      rw [fieldPoint,Category.assoc]
      exact F.ratio i
    exact (hr.inverse d.m.ident).value ht setup d.b
  have hal : V.IntegralFamily M F d :=
    fun x i v _ => d.integral_equation x setup hH (F.s i) v
  refine ⟨d,V.integral_near setup hH d F.s 1 zero_lt_one F.gen hlow F.k h₀ _ ?_,?_,hal⟩
  · intro i
    obtain ⟨z,hz⟩ := hw i
    exact ⟨z,hz.trans (he i).symm⟩
  have hnj : valOf d.b (V.fromFamily M F j) V.fieldPoint trivial ≠ 0 := by
    rw [(div_eq_iff h₀).mp (he j)]
    exact mul_ne_zero hj h₀
  obtain ⟨U,hU,hu⟩ := Fibre.generates_near setup hH d.b (V.fromFamily M F j) V.fieldPoint hnj
  refine ⟨U,hU,?_⟩
  intro x hx
  have hn := ((setup.fibre d.b x.val).unit _ _ (hu _ hx)).ne_zero
  exact ⟨hn,hal x j,d₀.normalized_unit x setup hH F.s hgen (d₀.regular_ratios F.s) j hn⟩

theorem integral_correction (setup : Setup) (hF : F.Over κ₀) (x : α → E)
    (hx : ∀ j, F.Has (κ₀ (x j))) :
    let _ := ρ.toAlgebra
    ∀ b : BaseForm K x, ∃ D : V.Correction M F b.order (aeval x b.P),
      V.IntegralFamily M D.G D.d := by
  intro _ b
  obtain ⟨G,z,hz,hG,⟨j,hj⟩,hp⟩ := V.arithmetic_form M F setup hF x hx b b.order
  have hn : G.w j ≠ 0 := by
    rw [hj]
    exact (map_ne_zero _).mpr (mul_ne_zero ((map_ne_zero _).mpr hz) b.nz)
  obtain ⟨d,hi,hc,hu⟩ := V.selected_integral M G setup hG j hn
  exact ⟨⟨G,d,j,hi,hc,z,hz,hj,hp⟩,hu⟩

end RPH.ModelHeight.Cover
