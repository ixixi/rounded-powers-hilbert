module

public import RPH.LogSpread

@[expose] public section


/-! Extend the integral comparison of differential frames near a given
point, using finitely many algebra generators of its affine neighborhood. -/
noncomputable section
open Filter Topology Module NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.Projection RPH.ModelHeight RPH.Laurent RPH.Series
namespace RPH.LogForm
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
variable {K E Ω α : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    [Algebra K E] [Algebra E Ω] [Algebra K Ω]
    [IsScalarTower E (RingOf E f.s l) Ω] [IsScalarTower K E Ω]
    (σ : V.X.functionField ≃+* Ω)
    (hσ : Compatible V σ) (hρ : ρ = algebraMap K E)
include hσ hρ

theorem nearby_derivation (y : V.X) (δ : Derivation K Ω Ω)
    (hδ : ∀ t ∈ (fromStalk σ y).range, δ t ∈ (fromStalk σ y).range) :
    ∀ᶠ z in 𝓝 y, ∀ t ∈ (fromStalk σ z).range, δ t ∈ (fromStalk σ z).range := by
  obtain ⟨U,ha,hy,_⟩ := exists_isAffineOpen_mem_and_subset (X := V.X)
    (x := y) (U := ⊤) trivial
  have : Nonempty U := ⟨⟨y,hy⟩⟩
  let _ := (constants V U).toAlgebra
  let e := (Scheme.ΓSpecIso (.of K)).inv
  have he : e.hom.Smooth := RingHom.Smooth.of_bijective (ConcreteCategory.bijective_of_isIso e)
  have hg := V.π.smooth_appLE (isAffineOpen_top _) ha (by simp)
  have : Algebra.Smooth K Γ(V.X,U) := RingHom.smooth_algebraMap.mp (he.comp hg)
  obtain ⟨s,hs⟩ := (inferInstance : Algebra.FiniteType K Γ(V.X,U)).out
  have H (t : Γ(V.X,U)) : ∀ᶠ z in 𝓝 y, δ (inField σ U t) ∈ (fromStalk σ z).range :=
    nearby σ (hδ _ ⟨_,fromStalk_germ σ hy t⟩)
  have hc (t : K) : inField σ U (algebraMap K Γ(V.X,U) t) = algebraMap K Ω t := by
    have hg : supp V.fieldPoint ∈ U := by
      rw [Dimension.chart_generic V.i V.ι V.inj]
      exact ((genericPoint_spec V.X).mem_open_set_iff U.isOpen).mpr ⟨y,trivial,hy⟩
    rw [IsScalarTower.algebraMap_apply K E Ω]
    exact (hσ _ hg _).trans (constants_at_field U hρ hg t)
  filter_upwards [U.isOpen.mem_nhds hy,(eventually_all_finset s).mpr (fun t _ => H t)]
    with z hz h
  exact derivation_stalk σ ha ⟨z,hz⟩ δ
    (derivation_algebra (inField σ U) (fromStalk σ z).range (fun t => ⟨_,fromStalk_germ σ hz t⟩) hc δ s hs h)

theorem nearby_frame [Finite α] (y : V.X) (δ : α → Derivation K Ω Ω)
    (hδ : IntegralFrame (fromStalk σ y).range δ) :
    ∀ᶠ z in 𝓝 y, IntegralFrame (fromStalk σ z).range δ := by
  filter_upwards [eventually_all.mpr (fun i =>
    nearby_derivation σ hσ hρ y (δ i) (fun t ht => hδ _ ht i))] with z hz t ht i
  exact hz i t ht

end RPH.LogForm
