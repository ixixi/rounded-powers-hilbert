module

public import RPH.ModelHeightFamily
public import RPH.ModelHeightArithmetic
public import RPH.HeightBigHermitian
public import RPH.HeightBigFrameApply

@[expose] public section


/-! The integral sections on the common model yield a normalized
metric and the prescribed section ratios on the original variety. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.Projection RPH.Laurent RPH.Series
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper Family.ft

variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω}
local notation "κ₀" => RingHom.comp (algebraMap (RingOf E f.s l) Ω)
  (algebraMap E (RingOf E f.s l))

namespace Cover
variable (V : Cover f P ρ η) (M : Arithmetic V.π) (F : Family (V.i ≫ M.j) V.ι)
    (setup : Setup)

include setup in
set_option maxHeartbeats 1000000 in
theorem normalized_family {T : Type} [Field T] (κ : T →+* Ω)
    (hw : ∀ i, ∃ z, κ z = F.w i) :
    ∃ (H : V.X.Modules) (_ : IsLine H) (d : Metric V.π H),
      IntegralGenerators V.i V.hi V.ι d κ ∧
      ∃ t : Γ(H,⊤), OAI.NumberTheory.Vojta.value d.b t V.fieldPoint trivial ≠ 0 ∧
        ∀ i, ∃ s : Γ(H,⊤), OAI.NumberTheory.Vojta.value d.b s V.fieldPoint trivial /
          OAI.NumberTheory.Vojta.value d.b t V.fieldPoint trivial = F.w i := by
  have hH := (setup.line _).pull M.j F.H F.line
  obtain ⟨b⟩ := (setup.line _).coords _ hH
  obtain ⟨m⟩ := ((setup.arithmetic V.π).weil _ hH).hermitian b
  let d₀ : Metric V.π (pb M.j F.H) := ⟨M.model F.H F.line,b,m⟩
  have : Nonempty F.I := ⟨F.k⟩
  let hgen := d₀.generic_generation F.s F.gen
  let d := d₀.normalized F.s setup hgen (d₀.regular_ratios F.s)
  have hlow : d.lower F.s 1 := d₀.normalized_lower F.s setup hgen (d₀.regular_ratios F.s)
  let t := restrictSection d.m (F.s F.k)
  have ht (x) : Generates _ t (V.i x) trivial :=
    pull_generator d.m.ident (F.s F.k) (V.i x) trivial (F.frame x)
  have he (i) : OAI.NumberTheory.Vojta.value d.b (restrictSection d.m (F.s i)) V.fieldPoint trivial /
      OAI.NumberTheory.Vojta.value d.b t V.fieldPoint trivial = F.w i := by
    have hr : Ratio (V.fieldPoint ≫ M.j) (F.s F.k) (F.s i) (F.w i) := by
      rw [fieldPoint,Category.assoc]
      exact F.ratio i
    exact (hr.inverse d.m.ident).value (ht _) setup d.b
  obtain ⟨g,hg,hu,hv⟩ := V.integral_of_frame setup d F.s F.k ht
  refine ⟨_,hH,d,⟨F.I,F.ft,F.s,g,1,zero_lt_one,F.gen,hlow,?_,⟨F.k,hg⟩,fun y => hv K y⟩,
    t,((setup.fibre d.b V.fieldPoint).unit t trivial (ht _)).ne_zero,
    fun i => ⟨restrictSection d.m (F.s i),he i⟩⟩
  intro i
  obtain ⟨z,hz⟩ := hw i
  exact ⟨z,hz.trans ((he i).symm.trans (hu i))⟩

include setup in
theorem big_family (W : Finset Ω)
    (hw : let _ := (RingHom.comp κ₀ ρ).toAlgebra
          Algebra.IsAlgebraic (IntermediateField.adjoin K (↑W : Set Ω)) Ω)
    (hs : ∀ w ∈ W, ∃ i, F.w i = w) :
    ∃ (H : V.X.Modules) (_ : IsLine H) (_ : Big V.π H) (d : Metric V.π H),
      IntegralGenerators V.i V.hi V.ι d (RingHom.id Ω) := by
  obtain ⟨H,hH,d,hg,t,ht,hr⟩ := V.normalized_family M F setup (RingHom.id Ω) (fun _ => ⟨_,rfl⟩)
  refine ⟨H,hH,V.big_of_generating_ratios setup hH W hw d.b t ht ?_,d,hg⟩
  intro w h
  obtain ⟨i,rfl⟩ := hs w h
  exact hr i

end Cover
end RPH.ModelHeight
