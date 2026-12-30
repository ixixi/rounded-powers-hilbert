module

public import RPH.ModelHeightFrames
public import RPH.ModelHeightUnit
public import RPH.HeightBigShrink

@[expose] public section


/-! A specified polynomial section has norm at most one everywhere
it is nonzero, for the normalized metric on the augmented family. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.Projection RPH.Laurent RPH.Series
open scoped Classical
namespace RPH.ModelHeight.Cover
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper Family.ft
variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K}
    {P : Split (f.W c) p l} [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω}
    (V : Cover f P ρ η) (M : Arithmetic V.π) (F : Family (V.i ≫ M.j) V.ι)
    (setup : Setup)
local notation "κ₀" => RingHom.comp (algebraMap (RingOf E f.s l) Ω)
  (algebraMap E (RingOf E f.s l))
local notation "valOf" => OAI.NumberTheory.Vojta.value

def Controlled {H : V.X.Modules} (d : Metric V.π H) (t : Γ(H,⊤)) : Prop :=
  ∃ U : V.X.Opens, supp V.fieldPoint ∈ U ∧
    ∀ x : Pt V.π K, supp x.val ∈ U →
      let a := valOf d.b t x.val trivial
      a ≠ 0 ∧
      (∀ (v : FinitePlace K) (r : K), d.Equation x a v r → v r ≤ 1) ∧
      (∀ S : Finset (FinitePlace K), ∀ v, d.normAt x a S v ≤ 1)

include setup in
set_option maxHeartbeats 900000 in
theorem selected (hw : F.Over κ₀) (j : F.I) (hj : F.w j ≠ 0) :
    ∃ d : Metric V.π (pb M.j F.H),
      V.IntegralNear d κ₀ ∧ V.Controlled d (V.fromFamily M F j) := by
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
  refine ⟨d,V.integral_near setup hH d F.s 1 zero_lt_one F.gen hlow F.k h₀ _ ?_,?_⟩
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
  exact ⟨hn,fun v _ => d.integral_equation x setup hH (F.s j) v,
    d₀.normalized_unit x setup hH F.s hgen (d₀.regular_ratios F.s) j hn⟩

end RPH.ModelHeight.Cover
