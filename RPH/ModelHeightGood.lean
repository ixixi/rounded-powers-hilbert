module

public import RPH.ModelHeightPoleEval

@[expose] public section


/-! Regular coefficients on a finite family of affine opens have
integral values off a fixed finite set, once the generators do. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.ModelHeight.Fibre RPH.Projection RPH.Laurent RPH.LogForm
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
variable {K E Ω C : Type} [Field K] [NumberField K] [Field E] [Field Ω] [CommRing C]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} (V : Cover f P ρ η)

theorem finite_values [Algebra K C] (A : Finset C) (z : C)
    (h : z ∈ Algebra.adjoin K (↑A : Set C)) :
    ∃ S : Finset (FinitePlace K), ∀ v ∉ S, ∀ φ : C →ₐ[K] K,
      (∀ t ∈ A, v (φ t) ≤ 1) → v (φ z) ≤ 1 := by
  induction h using Algebra.adjoin_induction with
  | mem z hz => exact ⟨∅,fun _ _ _ hφ => hφ z hz⟩
  | algebraMap b =>
    by_cases hb : b = 0
    · exact ⟨∅,fun _ _ _ _ => by simp [hb]⟩
    obtain ⟨S,hS⟩ := Moving.units_off_finite (x := fun _ : Unit => b) (fun _ => hb)
    refine ⟨S, fun v hv φ _ => ?_⟩
    rw [φ.commutes]
    exact (hS v hv ()).le
  | add z w _ _ hz hw =>
    obtain ⟨S,hS⟩ := hz
    obtain ⟨T,hT⟩ := hw
    refine ⟨S ∪ T,fun v hv φ hφ => ?_⟩
    rw [map_add]
    exact (v.add_le _ _).trans (max_le (hS _ (Finset.notMem_union.mp hv).1 φ hφ)
      (hT _ (Finset.notMem_union.mp hv).2 φ hφ))
  | mul z w _ _ hz hw =>
    obtain ⟨S,hS⟩ := hz
    obtain ⟨T,hT⟩ := hw
    refine ⟨S ∪ T,fun v hv φ hφ => ?_⟩
    rw [map_mul,map_mul]
    exact (mul_le_of_le_one_right (v.val.nonneg _)
      (hT _ (Finset.notMem_union.mp hv).2 φ hφ)).trans (hS _ (Finset.notMem_union.mp hv).1 φ hφ)

namespace Cover

def AffineGenerators (U : V.X.Opens) (A : Finset Γ(V.X,U)) : Prop :=
  let _ := (constants V U).toAlgebra
  Algebra.adjoin K (↑A : Set Γ(V.X,U)) = ⊤

theorem affine_generators (U : V.X.Opens) (ha : IsAffineOpen U) :
    ∃ A, V.AffineGenerators U A := by
  have hg := V.π.finiteType_appLE (isAffineOpen_top _) ha (by simp)
  have hc : (constants V U).FiniteType := hg.comp
    (RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (.of K)).inv).surjective)
  let _ := (constants V U).toAlgebra
  have hf : Algebra.FiniteType K Γ(V.X,U) := hc
  exact hf.1

theorem integral_at (U : V.X.Opens) (A : Finset Γ(V.X,U)) (ha : V.AffineGenerators U A)
    (z : Γ(V.X,U)) :
    ∃ S : Finset (FinitePlace K), ∀ v ∉ S, ∀ (x : Pt V.π K) (hx : supp x.val ∈ U),
      let φ := scalar (evalAt x.val) U hx
      (∀ t ∈ A, v (φ t) ≤ 1) → v (φ z) ≤ 1 := by
  let _ := (constants V U).toAlgebra
  have h : Algebra.adjoin K (↑A : Set Γ(V.X,U)) = ⊤ := ha
  obtain ⟨S,hS⟩ := finite_values (K := K) A z (by rw [h]; trivial)
  refine ⟨S,fun v hv x hx => ?_⟩
  let φ := scalar (evalAt x.val) U hx
  have hc (c : K) : φ (algebraMap K Γ(V.X,U) c) = algebraMap K K c := by
    let i : U ⟶ ⊤ := homOfLE le_top
    change evalAt x.val (V.X.presheaf.germ U _ hx
      (V.X.presheaf.map i.op (V.π.appTop ((Scheme.ΓSpecIso (.of K)).inv c)))) = _
    rw [V.X.presheaf.germ_res_apply]
    exact evalAt_const x.val x.property c
  exact hS v hv { φ with commutes' := hc }

end Cover
end RPH.ModelHeight
