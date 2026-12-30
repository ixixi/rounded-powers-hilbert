module

public import RPH.LogProjective

@[expose] public section


/-! Construction of the local differential data from the resolved
graph. The normalization of the rational top form can be specified
separately from the local choice of transcendence basis. -/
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

include hσ hρ h
set_option maxHeartbeats 650000 in
theorem data_at (y : V.X) {n : ℕ} (b : Fin n → E) (hb : IsTranscendenceBasis K b)
    (x : Fin n → O y) (hx : fromStalk σ y ∘ x = algebraMap E Ω ∘ b)
    (r : Ω) (hr : r ≠ 0) (a₀ : O y) (ha : a₀ ≠ 0)
    (hc : r * fromStalk σ y a₀ ∈ (fromStalk σ y).range) :
    ∃ L : LocalData V y, L.embed = fromStalk σ y ∧ L.r = r ∧ L.a₀ = a₀ ∧
      HEq L.base b ∧ HEq L.x x := by
  let _ := (stalkConstants V y).toAlgebra
  let _ := (fromStalk σ y).toAlgebra
  have := stalk_tower σ hσ hρ y
  have := fraction_stalk σ y
  obtain ⟨_,m,d,hp,hd⟩ := regular_stalk V h y
  obtain ⟨B⟩ := fibre_basis σ hσ hρ y hb
  choose u hu using projective_zero σ hσ hd
  choose v hv using projective_translate σ hσ hd hρ
  have he (c : K) : (algebraMap (RingOf E f.s l) Ω).comp
      (algebraMap E (RingOf E f.s l)) (ρ c) = algebraMap K Ω c := by
    rw [hρ,RingHom.comp_apply,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]
  exact ⟨⟨he,m,d,hp,hd,n,B,x,b,hb,hx,r,a₀,hr,ha,hc,projective_torus σ hσ hd,
    u,hu,v,hv⟩,rfl,rfl,rfl,HEq.rfl,HEq.rfl⟩

theorem local_bases [Fintype α] (x : α → E)
    (hx : IntermediateField.adjoin K (Set.range x) = ⊤) (hV : V.extendsOn (baseValues x Ω)) :
    ∃ L : ∀ y, LocalData V y, ∀ y, (L y).embed = fromStalk σ y := by
  have aux (y : V.X) : ∃ L : LocalData V y, L.embed = fromStalk σ y := by
    obtain ⟨n,b,c,hb,hc⟩ := projective_parameters σ hσ x hx hV y
    obtain ⟨L,he,_⟩ := data_at σ hσ hρ h y b hb c hc 1 one_ne_zero 1 one_ne_zero
      (by rw [one_mul]; exact ⟨_,rfl⟩)
    exact ⟨L,he⟩
  exact Classical.skolem.mp aux

end RPH.LogForm
