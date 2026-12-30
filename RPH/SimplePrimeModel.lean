module

public import RPH.SimplePrimeSections
public import RPH.SimplePrimePole
public import RPH.ModelCommon

@[expose] public section


/-! Apply the squarefree horizontal bound and the vertical correction to a
single smooth model with both logarithmic metrics. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.ModelHeight RPH.Projection RPH.Laurent RPH.LogForm RPH.DivisorOrder RPH.Series
open scoped Classical
namespace RPH.SimplePrime
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} (f : LocalFrame a K) (P : Split (f.W c) p l)
    [Algebra (RingOf E f.s l) Ω] [Algebra (TorusField E f.s l) Ω]
    [IsScalarTower (RingOf E f.s l) (TorusField E f.s l) Ω]
    [FiniteDimensional (TorusField E f.s l) Ω]

set_option maxHeartbeats 3200000 in
theorem twin_model (setup : Setup) (hreg : RegularFactorial) (ρ : K →+* E)
    (hρ : FiniteParameters ρ) (Q : RingOf E f.s l) (hQ : Squarefree Q)
    (hsurj : Function.Surjective (algebraMap (TorusField E f.s l) Ω))
    (S₀ : Finset (FinitePlace K)) :
    ∃ (V : Cover f P ρ ((algebraMap (RingOf E f.s l) Ω Q)⁻¹)) (Y : Extra V),
      TwinSections Y S₀ ∧ ∃ (H : V.X.Modules), IsLine H ∧ Big V.π H ∧
        ∃ a₀ : Metric V.π H, IntegralGenerators V.i V.hi V.ι a₀ (RingHom.id Ω) := by
  obtain ⟨I,hI,x,n,u,j,B,hx,hu,hj,_,_⟩ := exists_parameter_model setup ρ hρ
  let η := (algebraMap (RingOf E f.s l) Ω Q)⁻¹
  let κ := (algebraMap (RingOf E f.s l) Ω).comp (algebraMap E (RingOf E f.s l))
  let _ := ρ.toAlgebra
  let _ := κ.toAlgebra
  let _ := (κ.comp ρ).toAlgebra
  have : IsScalarTower K E Ω := .of_algebraMap_eq' rfl
  have : IsScalarTower E (RingOf E f.s l) Ω := .of_algebraMap_eq' rfl
  obtain ⟨V,_,hd,⟨τ⟩,⟨Y⟩⟩ := extra_over_base f P setup hreg ρ hρ B η ∅
  obtain ⟨G,hg,_⟩ := τ.simultaneous_resolution hreg hd hu j hj (fun σ : K ≃ₐ[ℚ] K => Sum.inl σ)
  obtain ⟨hb,ht,hz,hbdy⟩ := hg none
  have hmem (i) : u i ∈ Set.range x := ⟨j i,(hj i).symm⟩
  obtain ⟨σ,hσ⟩ := field_identification V
  obtain ⟨L,H,hH,d,b,R,S,he,hj',hcoh,hb',hpair,_,_,hsq,hr',hin⟩ :=
    τ.logarithmic_model setup hσ rfl hreg u hu hmem
  have hg₀ : τ.ZeroChart (G none) := by
    refine ⟨hb,ht,hz,?_⟩
    rw [hbdy,Scheme.IdealSheafData.support_radical,Scheme.IdealSheafData.support_comap]
    rfl
  obtain ⟨β,p₀,_,_,hβ,hp₀,_⟩ := hsq
  obtain ⟨d',R',hcmp,hin'⟩ := hpair.enlarge setup hσ he hH Y.D Y.snc Y.contains
  obtain ⟨A⟩ := RPH.ProjectiveLine.pencil
  obtain ⟨M,F,j₁,hF,hj₁,hc⟩ := τ.segre A setup
  have hJac := τ.jacobian_decomposition setup hσ rfl hg₀ hu hβ hp₀ he hj'
  obtain ⟨J⟩ := twin_equations M F L σ Y j₁ hj₁ hσ he hcoh hreg hx rfl setup (by
    intro C _ _ _ _ _ _ r _ h1 hη y e hs D hD hδ A hA ha δ hδ'
    exact hJac.horizontal_simple (he y) setup Q hQ rfl hsurj h1 hη hs hD hδ hA ha δ hδ')
  obtain ⟨D,hd',_⟩ := τ.vertical hσ setup hF (fun i => ⟨j₁ i,hj₁ i⟩) hc J.form
  obtain ⟨U,hs,hU,ho⟩ := outside_twin d b R S d' R' setup hσ he hr' hd' hcmp
    (corrected_twin_at hj₁ hσ rfl setup J D) S₀
  obtain ⟨r,hr,h⟩ := twin_sections b S d d' setup hH hb' hin hin' S₀ U hs hU ho
  have hw (j) : (V.localize r hr).i ≫ G none ≫ ChartTarget.coord B.X f.s l (.inr j) =
      atValue (OverBase.affineValue (V.localize r hr) none j) ≫ ProjectiveLine.chart := by
    change (restrictChart r ≫ V.i) ≫ G none ≫ ChartTarget.coord B.X f.s l (.inr j) =
      atValue (algebraMap V.R (Localization.Away r) (V.u (.inr j))) ≫ ProjectiveLine.chart
    rw [Category.assoc,hz,← Category.assoc]
    exact congrArg (· ≫ ProjectiveLine.chart)
      (atValue_map (algebraMap V.R (Localization.Away r)) (V.u (.inr j)))
  obtain ⟨_,H₁,hH₁,d₁,_,_,_,hbig,hi⟩ := (τ.localize r hr).target_bundle setup A u hu hmem (G none) hb ht hw
  exact ⟨V.localize r hr,Y.localize r hr,h,H₁,hH₁,hbig,d₁,hi⟩

end RPH.SimplePrime
