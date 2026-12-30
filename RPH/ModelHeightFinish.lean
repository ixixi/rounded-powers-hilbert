module

public import RPH.ModelHeightReach

@[expose] public section


/-! The model comparison for the logarithmic equation is used before
the branch ideal, pole function, or valuation is used to select an
exponent or a correction. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.Projection RPH.Laurent RPH.LogForm RPH.DivisorOrder RPH.Series RPH.VojtaUse
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
variable {K : Type} [Field K] [NumberField K] {k : ℕ} {a : ℕ → Fin k → ℝ} (f : LocalFrame a K)

def LogComparison : Prop :=
  ∀ (c : ℕ), c < f.M → ∀ (p l : ℕ) (P : Split (f.W c) p l)
    (E : Type) [Field E] (ρ : K →+* E), FiniteParameters ρ →
  ∀ (Ω : Type) [Field Ω] [Algebra (RingOf E f.s l) Ω] [Algebra (TorusField E f.s l) Ω]
    [IsScalarTower (RingOf E f.s l) (TorusField E f.s l) Ω]
    [FiniteDimensional (TorusField E f.s l) Ω] (η : Ω) (V : Cover f P ρ η),
    let κ := (algebraMap (RingOf E f.s l) Ω).comp (algebraMap E (RingOf E f.s l))
    let _ := ρ.toAlgebra
    let _ := κ.toAlgebra
    let _ := (κ.comp ρ).toAlgebra
    ∀ (n : ℕ) (u : Fin n → E), IsTranscendenceBasis K u →
    V.extendsOn (baseValues u Ω) → ∀ (σ : V.X.functionField ≃+* Ω), Compatible V σ →
    ∀ L : ∀ y, LocalData V y, (∀ y, (L y).embed = fromStalk σ y) →
      (∀ y, JEquation σ u y (L y).j) → Cover.Paired L

set_option maxHeartbeats 1250000 in
theorem log_of_comparison (setup : Setup) (h : BranchPurity) (hreg : RegularFactorial)
    (comp : LogComparison f) : BranchLogSections f := by
  intro c hc p l P E _ ρ hρ Ω _ _ _ _ _ q _ hq hn v hv η hη hr
  let κ := (algebraMap (RingOf E f.s l) Ω).comp (algebraMap E (RingOf E f.s l))
  let _ := ρ.toAlgebra
  let _ := κ.toAlgebra
  let _ := (κ.comp ρ).toAlgebra
  have : IsScalarTower K E Ω := .of_algebraMap_eq' rfl
  have : IsScalarTower E (RingOf E f.s l) Ω := .of_algebraMap_eq' rfl
  obtain ⟨W,hW⟩ := show (⊤ : IntermediateField K E).FG from hρ
  let x := ((↑) : (↑W : Set E) → E)
  have hx : IntermediateField.adjoin K (Set.range x) = ⊤ := by
    rw [show Set.range x = (↑W : Set E) from Subtype.range_coe]
    exact hW
  obtain ⟨n,u,hu,_⟩ := regular_selection x hx (S := Set.range x)
    (fun i => Or.inl (Set.mem_range_self _))
  refine ⟨baseValues x Ω ∪ baseValues u Ω,?_⟩
  intro V hV
  have h₁ : V.extendsOn (baseValues x Ω) := fun t ht => hV t (Finset.mem_union_left _ ht)
  have h₂ : V.extendsOn (baseValues u Ω) := fun t ht => hV t (Finset.mem_union_right _ ht)
  obtain ⟨σ,hσ⟩ := field_identification V
  choose L he hj using fixed_form σ hσ rfl hreg u hu h₂
  have hcoh := equation_coherent σ hσ rfl u setup L he
    (fun y => zero_frame σ (L y) (he y) (hj y))
  have hpair := comp c hc p l P E ρ hρ Ω η V n u hu h₂ σ hσ L he hj
  exact Cover.reach setup h hreg q hq hn hr x hx h₁ σ hσ L he hcoh hpair

theorem pole_bound_of_comparison (setup : Setup) (theoremA : Truncated)
    (h : BranchPurity) (hreg : RegularFactorial) (comp : LogComparison f) : PoleBoundAt f := by
  obtain ⟨A⟩ := ProjectiveLine.pencil
  exact pole_bound_of_log f setup theoremA A (log_of_comparison f setup h hreg comp)

end RPH.ModelHeight
