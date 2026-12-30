module

public import RPH.LogSwitch

@[expose] public section


/-! A single nonzero rational top form, with the same correction at every
point, gives compatible equations on the entire projective cover. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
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
    [Algebra (TorusField E f.s l) Ω] [IsScalarTower (RingOf E f.s l) (TorusField E f.s l) Ω]
    [FiniteDimensional (TorusField E f.s l) Ω]
    (σ : V.X.functionField ≃+* Ω) (hσ : Compatible V σ)
    (hρ : ρ = algebraMap K E) (h : RegularFactorial)

def JEquation {n : ℕ} (u : Fin n → E) (y : V.X) (j : Ω) : Prop :=
  let g := fromStalk σ y
  ∃ (b : Module.Basis (Slots (Fin n) f.s l) Ω (KaehlerDifferential K Ω))
    (d : O y) (p : Fin n → Ω),
    DifferentialFrame g.range b ∧ idealAt V.D y = Ideal.span {d} ∧
    (∀ i, Infinity g.range (algebraMap E Ω (u i)) (p i)) ∧
    j = volume b (algebraMap E Ω ∘ u) (torusIn E Ω l) (affineIn E Ω f.s) *
      g d * (∏ i, p i ^ 2)

omit [IsScalarTower E (RingOf E f.s l) Ω] [IsScalarTower K E Ω]
    [Algebra (TorusField E f.s l) Ω] [IsScalarTower (RingOf E f.s l) (TorusField E f.s l) Ω]
    [FiniteDimensional (TorusField E f.s l) Ω] in
theorem zero_frame {n : ℕ} {u : Fin n → E} {y : V.X} (L : LocalData V y)
    (he : L.embed = fromStalk σ y) (h : JEquation σ u y L.j) :
    FrameEquation σ u y L.zeroEquation := by
  let _ := L.oa
  have := L.frac
  obtain ⟨b,d,p,hb,hd,hp,hj⟩ := h
  refine ⟨b,d,p,L.embed ∘ L.h₀,hb,hd,hp,?_,?_⟩
  · intro i
    rw [← he]
    exact infinity_chart L.prime (L.zero i)
  · rw [LocalData.zeroEquation,hj,map_prod]
    rfl

include hσ hρ h

set_option maxHeartbeats 850000 in
theorem fixed_form {n : ℕ} (u : Fin n → E) (hu : IsTranscendenceBasis K u)
    (hV : V.extendsOn (baseValues u Ω)) (y : V.X) :
    ∃ L : LocalData V y, L.embed = fromStalk σ y ∧ JEquation σ u y L.j := by
  classical
  let g := fromStalk σ y
  let _ := (stalkConstants V y).toAlgebra
  let _ := g.toAlgebra
  have := stalk_tower σ hσ hρ y
  have := fraction_stalk σ y
  have H (i) : algebraMap E Ω (u i) ∈ g.range ∨ ∃ t, g t * algebraMap E Ω (u i) = 1 := by
    obtain ⟨r,q,hr,hq⟩ := hV _ (Finset.mem_image_of_mem (algebraMap E Ω ∘ u) (Finset.mem_univ i))
    have h := two_coordinates σ hσ q r hq y
    rw [hr] at h
    exact h
  obtain ⟨v,x,p,r,hv,hx,hp,hr,ha,hc,hδ⟩ :=
    switch_parameters (s := f.s) (l := l) g u hu H
  obtain ⟨hreg,m,d,hprime,hd⟩ := regular_stalk V h y
  obtain ⟨B⟩ := fibre_basis σ hσ hρ y hv
  obtain ⟨hs,_⟩ := smooth_stalk V y
  obtain ⟨z,b,_,hb,_⟩ := extend_parameters B
  choose t ht using projective_zero σ hσ hd
  choose w hw using projective_translate σ hσ hd hρ
  have he (c : K) : (algebraMap (RingOf E f.s l) Ω).comp
      (algebraMap E (RingOf E f.s l)) (ρ c) = algebraMap K Ω c := by
    rw [hρ,RingHom.comp_apply,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]
  let L : LocalData V y := ⟨he,m,d,hprime,hd,n,b,x,v,hv,hx,r,∏ i, p i ^ 2,hr,ha,hc,
    projective_torus σ hσ hd,t,ht,w,hw⟩
  refine ⟨L,rfl,genericFrame Ω b,∏ i, d i,g ∘ p,
    exact_generic_frame b z hb,hd,hp,?_⟩
  change r * volume (genericFrame Ω b) (g ∘ x) (torusIn E Ω l) (affineIn E Ω f.s) *
    g (∏ i, d i) * g (∏ i, p i ^ 2) = _
  rw [hx,hδ]
  simp only [map_prod,map_pow,Function.comp_apply,g]

theorem coherent_bases [Fintype α] (x : α → E)
    (hx : IntermediateField.adjoin K (Set.range x) = ⊤) (hV : V.extendsOn (baseValues x Ω))
    (setup : Setup) :
    ∃ F : ∀ y, LocalData V y, (∀ y, (F y).embed = fromStalk σ y) ∧ Coherent F := by
  classical
  obtain ⟨n,u,hu,hr⟩ := regular_selection x hx (S := Set.range x)
    (fun i => Or.inl (Set.mem_range_self _))
  have hU : V.extendsOn (baseValues u Ω) := by
    intro b hb
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨j,hj⟩ := hr i
    apply hV
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,congrArg (algebraMap E Ω) hj⟩
  choose F he hc using fixed_form σ hσ hρ h u hu hU
  exact ⟨F,he,equation_coherent σ hσ hρ u setup F he
    (fun y => zero_frame σ (F y) (he y) (hc y))⟩

end RPH.LogForm
