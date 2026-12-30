module

public import RPH.JacobianPoles
public import RPH.HeightBoundCount
public import RPH.ModelCommon

@[expose] public section


/-! The pole bound on the simultaneous resolution, now through the
three heights. A height-one prime forces positive torus rank. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.Projection RPH.Laurent RPH.LogForm RPH.DivisorOrder RPH.Series RPH.VojtaUse
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
variable {K : Type} [Field K] [NumberField K] {k : ℕ} {a : ℕ → Fin k → ℝ} (f : LocalFrame a K)

set_option maxHeartbeats 3000000 in
theorem pole_bound_three_heights (setup : Setup) (theoremA : Truncated) (h : BranchPurity)
    (hreg : RegularFactorial) : PoleBoundAt f := by
  intro c _ p l P z m hm herr E _ ρ φ hρ hc hsml Ω _ _ _ _ _ ψ hψ q _ hq hn _ _ η _ hr
  obtain ⟨I,hI,x,n,u,j,B,hx,hu,hj,_,_⟩ := exists_parameter_model setup ρ hρ
  let κ := (algebraMap (RingOf E f.s l) Ω).comp (algebraMap E (RingOf E f.s l))
  let _ := ρ.toAlgebra
  let _ := κ.toAlgebra
  let _ := (κ.comp ρ).toAlgebra
  have : IsScalarTower K E Ω := .of_algebraMap_eq' rfl
  have : IsScalarTower E (RingOf E f.s l) Ω := .of_algebraMap_eq' rfl
  obtain ⟨V,_,hd,⟨τ⟩⟩ := cover_over_base_reduced f P setup ρ hρ B η ∅
  obtain ⟨G,hg,_⟩ := τ.simultaneous_resolution hreg hd hu j hj (fun σ : K ≃ₐ[ℚ] K => Sum.inl σ)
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
  obtain ⟨r,hnr,hs⟩ := τ.jacobian_poles setup h hreg q hq hn hr hx σ hσ L he hcoh
    ⟨H,hH,d,b,R,S,hb',hr',hin⟩ hg₀ hu hβ hp₀ hj'
  have hpos : 0 < f.s := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hS,_⟩ := hs
    have : CharZero E := charZero_of_injective_ringHom ρ.injective
    obtain ⟨F,hF,_⟩ := PrimePower.all_powers (E := E) (s := f.s) (l := l) Ω q hq
    exact Box.rank_pos f P hS hF
  have hw (j) : (V.localize r hnr).i ≫ G none ≫ ChartTarget.coord B.X f.s l (.inr j) =
      atValue (OverBase.affineValue (V.localize r hnr) none j) ≫ ProjectiveLine.chart := by
    change (restrictChart r ≫ V.i) ≫ G none ≫ ChartTarget.coord B.X f.s l (.inr j) =
      atValue (algebraMap V.R (Localization.Away r) (V.u (.inr j))) ≫ ProjectiveLine.chart
    rw [Category.assoc,hz,← Category.assoc]
    exact congrArg (· ≫ ProjectiveLine.chart)
      (atValue_map (algebraMap V.R (Localization.Away r)) (V.u (.inr j)))
  obtain ⟨A⟩ := ProjectiveLine.pencil
  obtain ⟨S',hS',hlow⟩ := (τ.localize r hnr).bounded_specialization setup theoremA A u hu hmem
    (G none) hb ht hw hpos hs
  exact ⟨S',hS',hlow m φ hm hc hsml z herr ψ hψ⟩

end RPH.ModelHeight
