module

public import RPH.LogComparison

@[expose] public section


/-! Simultaneous normalizations of local exterior products in the stalk
and in the function field. Both changes of basis are invertible. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta Module
open RPH.Projection RPH.ModelHeight RPH.Laurent RPH.Series RPH.ModelHeight.Fibre
open RPH.ModelHeight.Cover KaehlerDifferential
open scoped Classical
namespace RPH.LogForm
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
variable {K E Ω ι : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    {σ : V.X.functionField ≃+* Ω} (hσ : Compatible V σ)
    [Algebra K E] [Algebra E Ω] [Algebra K Ω] [IsScalarTower K E Ω]
    [IsScalarTower E (RingOf E f.s l) Ω] (hρ : ρ = algebraMap K E)
    [Fintype ι] [DecidableEq ι] {n : ℕ}

omit [DecidableEq ι] in
include hσ hρ in
set_option maxHeartbeats 850000 in
theorem exact_stalk {M : V.X.Modules} (b₀ : Basis ι Ω (KaehlerDifferential K Ω))
    (d : Relative V.π M) (hd : ∀ N : V.X.Modules, Function.Bijective (fun h : M ⟶ N =>
      d.postcomp h.val)) (y : V.X) (A : Basis (Fin n) (O y) (stalk M y)) :
    ∃ (a : Basis (Fin n) (O y) (stalk M y)) (b : Basis (Fin n) Ω (KaehlerDifferential K Ω)),
      DifferentialFrame (fromStalk σ y).range b ∧
      ∀ (U : V.X.Opens) [Nonempty U] (hy : y ∈ U) (s : Fin n → Γ(V.X,U)),
        fromStalk σ y (a.det (germRows U ⟨y,hy⟩ (fun i => d.d (s i)))) =
          b.det (D K Ω ∘ inField σ U ∘ s) := by
  let _ := (stalkConstants V y).toAlgebra
  let _ := (fromStalk σ y).toAlgebra
  have := stalk_tower σ hσ hρ y
  have := fraction_stalk σ y
  have := free_stalk V y
  let β := Module.Free.chooseBasis (O y) (KaehlerDifferential K (O y))
  let B := β.reindex ((genericFrame Ω β).indexEquiv b₀)
  obtain ⟨e,he⟩ := stalk_differentials d hd y A B
  let e₀ : stalk M y ≃ₗ[O y] KaehlerDifferential K (O y) := e
  have := LocallyOfFiniteType.isLocallyNoetherian V.π
  obtain ⟨hs,_⟩ := smooth_stalk V y
  obtain ⟨z,b,_,hb,_⟩ := extend_parameters (A.map e₀)
  refine ⟨b.map e₀.symm,genericFrame Ω b,exact_generic_frame b z hb,fun U _ hy s => ?_⟩
  let q := fun i => V.X.presheaf.germ U y hy (s i)
  have h₁ : (b.map e₀.symm).det (germRows U ⟨y,hy⟩ (fun i => d.d (s i))) =
      b.det (D K (O y) ∘ q) := by
    rw [Basis.det_map]
    apply congrArg b.det
    funext i
    exact (congrArg e₀ (stalkD_germ d y U hy (s i)).symm).trans (he _)
  have h₂ : D K Ω ∘ algebraMap (O y) Ω ∘ q = D K Ω ∘ inField σ U ∘ s := by
    funext i
    exact congrArg (D K Ω) (fromStalk_germ σ hy (s i))
  rw [h₁,← h₂]
  exact field_det b q

omit [NumberField K] in
theorem det_local_unit {C : Type} [CommRing C] {g : C →+* Ω} (hg : Function.Injective g)
    {b b' : Basis ι Ω (KaehlerDifferential K Ω)} (hb : DifferentialFrame g.range b)
    (hb' : DifferentialFrame g.range b') {v : C} (he : g v = b.det b') : IsUnit v := by
  obtain ⟨u,hu⟩ := determinant_unit hg b b' (frame_entries hb hb') (frame_entries hb' hb) b'
  rw [← Basis.det_apply,← Basis.det_apply,Basis.det_self,one_mul] at hu
  exact ⟨u,(hg (he.trans hu)).symm⟩

end RPH.LogForm
