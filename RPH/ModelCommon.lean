module

public import RPH.ModelCommonCore
public import RPH.BaseModelParameter
public import RPH.BaseJacobian

@[expose] public section

/-! The fixed-parameter construction using the sections cutting out precisely the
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


set_option maxHeartbeats 1800000 in
theorem charts_for (setup : Setup) (h : BranchPurity) (hreg : RegularFactorial)
    {J : Type} [Finite J] (w : J → RPH.Place K) : BranchCharts f := by
  intro c _ p l P E _ ρ hρ
  obtain ⟨I,hI,x,n,u,j,B,hx,hu,hj,_,_⟩ := exists_parameter_model setup ρ hρ
  intro Ω _ _ _ _ _ q _ hq hn _ _ η _ hr
  let κ := (algebraMap (RingOf E f.s l) Ω).comp (algebraMap E (RingOf E f.s l))
  let _ := ρ.toAlgebra
  let _ := κ.toAlgebra
  let _ := (κ.comp ρ).toAlgebra
  have : IsScalarTower K E Ω := .of_algebraMap_eq' rfl
  have : IsScalarTower E (RingOf E f.s l) Ω := .of_algebraMap_eq' rfl
  obtain ⟨V,_,hd,⟨τ⟩⟩ := cover_over_base_reduced f P setup ρ hρ B η ∅
  obtain ⟨G,hg,_⟩ := τ.simultaneous_resolution hreg hd hu j hj w
  obtain ⟨hb,ht,hz,hbdy⟩ := hg none
  have hmem (i) : u i ∈ Set.range x := ⟨j i,(hj i).symm⟩
  obtain ⟨σ,hσ⟩ := field_identification V
  obtain ⟨L,H,hH,d,b,R,S,he,hj',hcoh,hb',_,_,_,hsq,hr',hin⟩ :=
    τ.logarithmic_model setup hσ rfl hreg u hu hmem
  have hg₀ : τ.ZeroChart (G none) := by
    refine ⟨hb,ht,hz,?_⟩
    rw [hbdy,Scheme.IdealSheafData.support_radical,Scheme.IdealSheafData.support_comap]
    rfl
  obtain ⟨β,p₀,_,_,hβ,hp₀,_⟩ := hsq
  obtain ⟨r,hnr,hs⟩ := τ.jacobian_reach setup h hreg q hq hn hr hx σ hσ L he hcoh
    ⟨H,hH,d,b,R,S,hb',hr',hin⟩ hg₀ hu hβ hp₀ hj'
  obtain ⟨A⟩ := ProjectiveLine.pencil
  exact τ.chart_of_over setup A u hu hmem (G none) hb ht hz r hnr hs

theorem pole_bound_over_base (setup : Setup) (theoremA : Truncated) (h : BranchPurity)
    (hreg : RegularFactorial) : PoleBoundAt f :=
  pole_bound f setup theoremA
    (charts_for f setup h hreg (fun σ : K ≃ₐ[ℚ] K => Sum.inl σ))

end RPH.ModelHeight
