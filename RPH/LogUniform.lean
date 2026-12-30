module

public import RPH.LogCoherent

@[expose] public section


/-! The same J works for every projective chart. Its meromorphic
equations need not be effective before adding the infinity divisor. -/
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

variable {n : ℕ} {u : Fin n → E}

omit [Algebra K E] [IsScalarTower E (RingOf E f.s l) Ω] [IsScalarTower K E Ω] in
theorem j_related {y : V.X} {j j' : Ω} (h : JEquation σ u y j) (h' : JEquation σ u y j') :
    Related (fromStalk σ y) j j' := by
  let _ := (fromStalk σ y).toAlgebra
  have := fraction_stalk σ y
  have hi : Function.Injective (fromStalk σ y) := IsFractionRing.injective _ _
  obtain ⟨b,d,p,hb,hd,hp,rfl⟩ := h
  obtain ⟨b',d',p',hb',hd',hp',rfl⟩ := h'
  refine related_mul (related_mul (volume_unit hi hb hb' _ _ _)
    (related_span (hd.symm.trans hd'))) (related_prod ?_)
  intro i
  rw [pow_two,pow_two]
  have H := infinity_related hi (hp i) (hp' i)
  exact related_mul H H

variable (setup : Setup) (F : ∀ y, LocalData V y) (he : ∀ y, (F y).embed = fromStalk σ y)
    (hc : ∀ y, JEquation σ u y (F y).j)
include hσ hρ setup hc

theorem j_near (y : V.X) :
    ∃ e : Ω, ∀ᶠ z in 𝓝 y, JEquation σ u z e := by
  obtain ⟨U,hy,d,hd⟩ := boundary_frame V setup y
  have : Nonempty U := ⟨⟨y,hy⟩⟩
  obtain ⟨b,_,p,hb,_,hp,_⟩ := hc y
  let e := volume b (algebraMap E Ω ∘ u) (torusIn E Ω l) (affineIn E Ω f.s) *
    inField σ U d * (∏ i, p i ^ 2)
  refine ⟨e,?_⟩
  filter_upwards [U.isOpen.mem_nhds hy,differential_near σ hσ hρ y b hb,
    eventually_all.mpr (fun i => infinity_near σ (hp i))] with z hz hb hp
  refine ⟨b,V.X.presheaf.germ U z hz d,p,hb,hd _ hz,hp,?_⟩
  rw [fromStalk_germ σ hz]

include he in
theorem chart_near (v : RPH.Place K) (y : V.X) :
    ∃ e : Ω, ∀ᶠ z in 𝓝 y, Related (fromStalk σ z) e
      ((F z).j * (F z).embed (∏ i, (F z).h v i)) := by
  obtain ⟨e,h⟩ := j_near σ hσ hρ setup F hc y
  have hh (z : V.X) (i) :
      Infinity (fromStalk σ z).range (V.ι (translated f P V.u V.tor v i))
        ((F z).embed ((F z).h v i)) := by
    let _ := (F z).oa
    have := (F z).frac
    rw [← he]
    exact infinity_chart (F z).prime ((F z).affine v i)
  refine ⟨e * ∏ i, (F y).embed ((F y).h v i),?_⟩
  filter_upwards [h,eventually_all.mpr (fun i => infinity_near σ (hh y i))] with z hz ht
  let _ := (fromStalk σ z).toAlgebra
  have := fraction_stalk σ z
  rw [map_prod]
  exact related_mul (j_related σ hz (hc z))
    (related_prod (fun i => infinity_related (IsFractionRing.injective (O z) Ω) (ht i) (hh z i)))

end RPH.LogForm
