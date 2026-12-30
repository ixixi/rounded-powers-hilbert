module

public import RPH.LogCoordinate
public import RPH.LogFibre

@[expose] public section


/-! All the original and translated affine coordinates are regular
outside the single boundary prescribed by the resolution. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.Projection RPH.ModelHeight RPH.Laurent RPH.Series
namespace RPH.LogForm
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    (σ : V.X.functionField ≃+* Ω) (hσ : Compatible V σ)

theorem torus_reciprocal (V : Cover f P ρ η) (i : Fin f.s) :
    V.ι (V.u (.inl (i,false))) * torusIn E Ω l i = 1 := by
  rw [V.hu]
  change characterIn E Ω l (direction (i,false)) *
    characterIn E Ω l (Pi.single i 1) = 1
  rw [← character_mul]
  have he : direction (i,false) + Pi.single i 1 = (0 : Fin f.s → ℤ) := by
    ext j
    by_cases h : j = i <;> simp [direction,h]
  rw [he,character_zero]

include hσ

theorem original_regular (j : Index f.s l) (y : V.X) (hy : y ∉ V.D.support) :
    V.ι (V.u j) ∈ (fromStalk σ y).range := by
  have hi : y ∈ commonOpen V.q (fun _ => RPH.ProjectiveLine.chart) := by
    by_contra hh
    exact hy (show y ∈ (V.D.support : Set V.X) by rw [V.boundary]; exact hh)
  refine finite_coordinate σ hσ _ _ (V.hq j) y ?_
  rw [RPH.ProjectiveLine.openZero,← RPH.ProjectiveLine.chart_range]
  exact hi j

theorem original_units (y : V.X) (hy : y ∉ V.D.support) :
    ∃ t : Fin f.s → (O y)ˣ, torusIn E Ω l = fun i => fromStalk σ y (t i) := by
  have aux (i : Fin f.s) : ∃ x : (O y)ˣ, torusIn E Ω l i = fromStalk σ y x := by
    obtain ⟨u,hu⟩ := original_regular σ hσ (.inl (i,true)) y hy
    obtain ⟨v,hv⟩ := original_regular σ hσ (.inl (i,false)) y hy
    rw [V.hu] at hu
    have he : v * u = 1 := by
      let _ := (fromStalk σ y).toAlgebra
      have := fraction_stalk σ y
      apply IsFractionRing.injective (O y) Ω
      change fromStalk σ y (v*u) = fromStalk σ y 1
      rw [map_mul,map_one,hv,hu]
      exact torus_reciprocal V i
    exact ⟨⟨u,v,(mul_comm ..).trans he,he⟩,hu.symm⟩
  choose t ht using aux
  exact ⟨t,funext ht⟩

variable [Algebra K E] [Algebra E Ω] [Algebra K Ω]
    [IsScalarTower E (RingOf E f.s l) Ω] [IsScalarTower K E Ω] (hρ : ρ = algebraMap K E)
include hρ

theorem translated_regular (v : RPH.Place K) (j : Fin l) (y : V.X) (hy : y ∉ V.D.support) :
    V.ι (translated f P V.u V.tor v j) ∈ (fromStalk σ y).range := by
  let _ := (stalkConstants V y).toAlgebra
  let _ := (fromStalk σ y).toAlgebra
  have := stalk_tower σ hσ hρ y
  obtain ⟨t,ht⟩ := original_units σ hσ y hy
  have hc (b) : V.ι (algebraMap K V.R b) = algebraMap K Ω b := by
    rw [V.hc,hρ,RingHom.comp_apply,← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  rw [chart_translation f P _ _ _ hc V.hu V.ht,shifted]
  apply (fromStalk σ y).range.sub_mem
  · have h := original_regular σ hσ (.inr j) y hy
    rw [V.hu] at h
    exact h
  · apply (fromStalk σ y).range.sum_mem
    intro b _
    exact (fromStalk σ y).range.mul_mem (character_regular _ t ht b)
      ⟨algebraMap K (O y) _,(IsScalarTower.algebraMap_apply K (O y) Ω _).symm⟩

end RPH.LogForm
