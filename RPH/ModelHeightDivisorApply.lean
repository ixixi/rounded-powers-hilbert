module

public import RPH.ModelHeightDivisor

@[expose] public section


/-! The pole estimate using the sections cutting out precisely the
prescribed effective Cartier divisors on one model. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.Projection RPH.Laurent RPH.LogForm RPH.DivisorOrder RPH.Series RPH.VojtaUse
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
variable {K : Type} [Field K] [NumberField K] {k : ℕ} {a : ℕ → Fin k → ℝ} (f : LocalFrame a K)


set_option maxHeartbeats 1100000 in
theorem comparison_of_exact (setup : Setup) : LogComparison f := by
  intro c _ p l P E _ ρ _ Ω _ _ _ _ _ η V κ _ _ _ n u _ hV σ hσ L he hj
  have : IsScalarTower K E Ω := .of_algebraMap_eq' rfl
  have : IsScalarTower E (RingOf E f.s l) Ω := .of_algebraMap_eq' rfl
  obtain ⟨B,hB,d,b,R,S,hb,h⟩ := Cover.exact_pair setup hσ rfl u hV L he hj
  exact Cover.paired_of_exact h setup hσ he hB hb

set_option maxHeartbeats 1250000 in
theorem log_of_divisors (setup : Setup) (h : BranchPurity) (hreg : RegularFactorial) : BranchLogSections f := by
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
  obtain ⟨L,B,hB,d,b,R,S,he,_,hcoh,hb,_,_,_,hr',hin⟩ :=
    Cover.logarithmic_model setup hσ rfl hreg u hu h₂
  exact Cover.reach setup h hreg q hq hn hr x hx h₁ σ hσ L he hcoh
    ⟨B,hB,d,b,R,S,hb,hr',hin⟩

theorem pole_bound_of_divisors (setup : Setup) (theoremA : Truncated)
    (h : BranchPurity) (hreg : RegularFactorial) : PoleBoundAt f := by
  obtain ⟨A⟩ := ProjectiveLine.pencil
  exact pole_bound_of_log f setup theoremA A (log_of_divisors f setup h hreg)

end RPH.ModelHeight
