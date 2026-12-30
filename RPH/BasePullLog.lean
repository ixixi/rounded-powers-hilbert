module

public import RPH.BasePullSquare

@[expose] public section


/-! One choice of the two logarithmic frames realizes both the
effective divisors on the covering model and the pullback of A₀. -/
noncomputable section
open Filter Topology CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta MvPolynomial
open RPH.Projection RPH.GenericLaurent RPH.Laurent RPH.Series RPH.ModelHeight.Fibre RPH.LogForm
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Base.ring Base.alg Base.ft Base.dom Base.integral Base.op Base.proper Base.sm
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral Cover.op Cover.proper Cover.sm Family.ft
variable {K E Ω I : Type} [Field K] [Field E] [Field Ω] {ρ : K →+* E} {x : I → E}
    {B : Base ρ x} {β : B.X.functionField ≃+* E}

variable [NumberField K] {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {η : Ω} {V : Cover f P ρ η}
    {σ : V.X.functionField ≃+* Ω} (τ : OverBase V B)
local notation "κ₀" => RingHom.comp (algebraMap (RingOf E f.s l) Ω)
  (algebraMap E (RingOf E f.s l))

namespace OverBase
open Cover
variable [Algebra K E] [Algebra E Ω] [Algebra K Ω]
    [IsScalarTower E (RingOf E f.s l) Ω] [IsScalarTower K E Ω]
    [Algebra (TorusField E f.s l) Ω] [IsScalarTower (RingOf E f.s l) (TorusField E f.s l) Ω]
    [FiniteDimensional (TorusField E f.s l) Ω]
local notation "H₀" => logCanonicalBundle V.π V.D

set_option maxHeartbeats 1750000 in
theorem logarithmic_model {n : ℕ} (setup : Setup) (hσ : Compatible V σ)
    (hρ : ρ = algebraMap K E) (hreg : RegularFactorial)
    (u : Fin n → E) (hu : IsTranscendenceBasis K u) (hx : ∀ i, u i ∈ Set.range x) :
    ∃ (L : ∀ y, LocalData V y) (H : V.X.Modules) (_ : IsLine H)
      (d : Metric V.π H₀) (b : Metric V.π H)
      (R : RationalFrame (V := V) (H := H₀)) (S : RationalFrame (V := V) (H := H)),
      (∀ y, (L y).embed = fromStalk σ y) ∧ (∀ y, JEquation σ u y (L y).j) ∧ Coherent L ∧
      V.IntegralNear b κ₀ ∧ ExactPair d b R S L ∧
      DivisorOfPair d b R S L (fun y => ∏ i, (L y).h₀ i) ∧
      (∀ v, DivisorOfPair d b R S L (fun y => ∏ i, (L y).h v i)) ∧
      τ.Square b S σ u ∧ RegularPair d b R S L ∧ Inside d b R S := by
  have hV : V.extendsOn (baseValues u Ω) := by
    apply τ.extendsOn
    intro w hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨j,hj⟩ := hx i
    exact ⟨j,by rw [hj]; exact (IsScalarTower.algebraMap_apply E (RingOf E f.s l) Ω _).symm⟩
  obtain ⟨L,he,hj,hl,h₀,hv⟩ := all_effective σ hσ hρ hreg setup u hu hV
  obtain ⟨d,R,hr⟩ := exact_log_frame hσ hρ setup u L hj
  obtain ⟨H,hH,b,S,hb,hs⟩ := exact_square_frame u hσ setup hV
  have h : ExactPair d b R S L := by
    intro y U W hu hw
    obtain ⟨A,δ,p,hA,hδ,hp,hj'⟩ := hj y
    obtain ⟨r,hr'⟩ := hr y U hu A δ hA hδ
    obtain ⟨s,hs'⟩ := hs y W hw p hp
    refine ⟨r*s,?_⟩
    rw [hr',hs',hj',he,Units.val_mul,map_mul]
    ring
  have log := (setup.variety V.π).log V.sm
  have hL := (log.canonical V.D (log.snc V.D V.snc)).1
  have hh := realizes_of_exact h
  exact ⟨L,H,hH,d,b,R,S,he,hj,hl,hb,h,
    divisor_of_exact h _ (zeroCoefficient L) (fun y => (L y).regular_zero.choose_spec) h₀,
    fun v => divisor_of_exact h _ (coefficient L v) (coefficient_eq L v) (hv v),
    τ.square b S hσ hx hs,RealizesJ.regular d b R S hh setup,
    uniform_bound d b R S setup hL hH hσ he hh⟩

end OverBase
end RPH.ModelHeight
