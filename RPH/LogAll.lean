module

public import RPH.LogDivisor

@[expose] public section


/-! One fixed top form and one smooth projective variety for all
translates, including the original unshifted affine coordinates. -/
noncomputable section
open Filter Topology NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.Projection RPH.ModelHeight RPH.Laurent RPH.Series
namespace RPH.LogForm
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
variable {Ω : Type} [Field Ω]
variable {K E : Type} [Field K] [NumberField K] [Field E]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    [Algebra K E] [Algebra E Ω] [Algebra K Ω]
    [IsScalarTower E (RingOf E f.s l) Ω] [IsScalarTower K E Ω]
    [Algebra (TorusField E f.s l) Ω] [IsScalarTower (RingOf E f.s l) (TorusField E f.s l) Ω]
    [FiniteDimensional (TorusField E f.s l) Ω]
    (F : ∀ y, LocalData V y)

def zeroCoefficient (y : V.X) : O y := (F y).regular_zero.choose

theorem zero_cartier (σ : V.X.functionField ≃+* Ω) (he : ∀ y, (F y).embed = fromStalk σ y)
    (hc : Coherent F) :
    ∃ D : V.X.IdealSheafData, IsEffectiveCartier D ∧
      ∀ y, idealAt D y = Ideal.span {zeroCoefficient F y} := by
  have := LocallyOfFiniteType.isLocallyNoetherian V.π
  have := QuasiCompact.compactSpace_of_compactSpace V.π
  have H (y : V.X) : fromStalk σ y (zeroCoefficient F y) = (F y).zeroEquation := by
    rw [← he]
    exact (F y).regular_zero.choose_spec
  have hn (y : V.X) : fromStalk σ y (zeroCoefficient F y) ≠ 0 := by
    rw [H,LocalData.zeroEquation,map_prod]
    apply mul_ne_zero (F y).j_ne_zero
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    let _ := (F y).oa
    have := (F y).frac
    rcases infinity_chart (F y).prime ((F y).zero i) with ⟨h,_⟩|⟨h,_⟩
    · exact h.symm ▸ one_ne_zero
    · exact left_ne_zero_of_mul_eq_one h
  refine effective_glue _ fun y => local_effective σ _ hn y ?_
  obtain ⟨U,hy,e,hU⟩ := hc y
  refine ⟨e,?_⟩
  filter_upwards [U.isOpen.mem_nhds hy] with z hz
  rw [H,← he]
  exact hU z hz

def AllEffective : Prop :=
  (∃ D : V.X.IdealSheafData, IsEffectiveCartier D ∧
      ∀ y, idealAt D y = Ideal.span {zeroCoefficient F y}) ∧
  ∀ v : RPH.Place K, ∃ D : V.X.IdealSheafData, IsEffectiveCartier D ∧
      ∀ y, idealAt D y = Ideal.span {coefficient F v y}

variable (σ : V.X.functionField ≃+* Ω) (hσ : Compatible V σ) (hρ : ρ = algebraMap K E)
    (h : RegularFactorial) (setup : Setup)
include hσ hρ h setup

theorem all_effective {n : ℕ} (u : Fin n → E) (hu : IsTranscendenceBasis K u)
    (hU : V.extendsOn (baseValues u Ω)) :
    ∃ L : ∀ y, LocalData V y, (∀ y, (L y).embed = fromStalk σ y) ∧
      (∀ y, JEquation σ u y (L y).j) ∧ Coherent L ∧ AllEffective L := by
  choose L he hj using fixed_form σ hσ hρ h u hu hU
  have hc := equation_coherent σ hσ hρ u setup L he (fun y => zero_frame σ (L y) (he y) (hj y))
  exact ⟨L,he,hj,hc,zero_cartier L σ he hc,fun v => chart_cartier L v σ hσ hρ setup he hj⟩

end RPH.LogForm
