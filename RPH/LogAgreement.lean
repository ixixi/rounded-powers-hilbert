module

public import RPH.LogVolume

@[expose] public section


/-! Compare the rational coefficients of the same logarithmic form on
a neighborhood using an arbitrary local generator of the boundary. -/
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

include hσ hρ in
theorem differential_near [Finite α] (y : V.X)
    (b : Basis α Ω (KaehlerDifferential K Ω)) (hb : DifferentialFrame (fromStalk σ y).range b) :
    ∀ᶠ z in 𝓝 y, DifferentialFrame (fromStalk σ z).range b := by
  choose u hu he using hb.2
  filter_upwards [nearby_frame σ hσ hρ y _ hb.1,eventually_all.mpr (fun i => nearby σ (hu i))]
    with z hz h
  exact ⟨hz,fun i => ⟨u i,h i,he i⟩⟩

variable {n : ℕ} (u : Fin n → E)

def FrameEquation (y : V.X) (e : Ω) : Prop :=
  let g := fromStalk σ y
  ∃ (b : Basis (Slots (Fin n) f.s l) Ω (KaehlerDifferential K Ω))
    (d : O y) (p : Fin n → Ω) (t : Fin l → Ω),
    DifferentialFrame g.range b ∧ idealAt V.D y = Ideal.span {d} ∧
    (∀ i, Infinity g.range (algebraMap E Ω (u i)) (p i)) ∧
    (∀ i, Infinity g.range (affineIn E Ω f.s i) (t i)) ∧
    e = volume b (algebraMap E Ω ∘ u) (torusIn E Ω l) (affineIn E Ω f.s) *
      g d * (∏ i, p i ^ 2) * ∏ i, t i

omit [Algebra K E] [IsScalarTower E (RingOf E f.s l) Ω] [IsScalarTower K E Ω] in
theorem equation_related {y : V.X} {e e' : Ω}
    (h : FrameEquation σ u y e) (h' : FrameEquation σ u y e') :
    Related (fromStalk σ y) e e' := by
  let _ := (fromStalk σ y).toAlgebra
  have := fraction_stalk σ y
  have hi : Function.Injective (fromStalk σ y) := IsFractionRing.injective _ _
  obtain ⟨b,d,p,t,hb,hd,hp,ht,rfl⟩ := h
  obtain ⟨b',d',p',t',hb',hd',hp',ht',rfl⟩ := h'
  refine related_mul (related_mul (related_mul (volume_unit hi hb hb' _ _ _)
    (related_span (hd.symm.trans hd'))) (related_prod ?_))
    (related_prod (fun i => infinity_related hi (ht i) (ht' i)))
  intro i
  rw [pow_two,pow_two]
  have H := infinity_related hi (hp i) (hp' i)
  exact related_mul H H

include hσ hρ in
set_option maxHeartbeats 650000 in
theorem equation_coherent (setup : Setup) (F : ∀ y, LocalData V y)
    (he : ∀ y, (F y).embed = fromStalk σ y)
    (hc : ∀ y, FrameEquation σ u y (F y).zeroEquation) : Coherent F := by
  intro y
  obtain ⟨U,hy,d,hd⟩ := boundary_frame V setup y
  have : Nonempty U := ⟨⟨y,hy⟩⟩
  obtain ⟨b,_,p,t,hb,_,hp,ht,_⟩ := hc y
  let e := volume b (algebraMap E Ω ∘ u) (torusIn E Ω l) (affineIn E Ω f.s) *
    inField σ U d * (∏ i, p i ^ 2) * ∏ i, t i
  have h : ∀ᶠ z in 𝓝 y, FrameEquation σ u z e := by
    filter_upwards [U.isOpen.mem_nhds hy,differential_near σ hσ hρ y b hb,
      eventually_all.mpr (fun i => infinity_near σ (hp i)),
      eventually_all.mpr (fun i => infinity_near σ (ht i))] with z hz hb hp ht
    refine ⟨b,V.X.presheaf.germ U z hz d,p,t,hb,hd _ hz,hp,ht,?_⟩
    rw [fromStalk_germ σ hz]
  obtain ⟨W,hw,hW,hy⟩ := mem_nhds_iff.mp h
  refine ⟨⟨W,hW⟩,hy,e,fun z hz => ?_⟩
  rw [he]
  exact equation_related σ u (hw hz) (hc z)

end RPH.LogForm
