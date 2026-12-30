module

public import RPH.LogIdentification
public import RPH.LogAlternating
public import RPH.LogRational

@[expose] public section


/-! Generic values of actual canonical sections, with the same
normalization and the same orientation on every open. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta Module
open RPH.Projection RPH.ModelHeight RPH.Laurent RPH.Series RPH.ModelHeight.Fibre
open RPH.ModelHeight.Cover KaehlerDifferential
open scoped Classical
namespace RPH.LogForm
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper

theorem field_det {K L C ι : Type} [Field K] [Field L] [CommRing C] [Algebra K C]
    [Algebra K L] [Algebra C L] [IsScalarTower K C L] [IsFractionRing C L]
    [Fintype ι] [DecidableEq ι] (b : Basis ι C (KaehlerDifferential K C)) (x : ι → C) :
    algebraMap C L (b.det (D K C ∘ x)) =
      (genericFrame L b).det (D K L ∘ algebraMap C L ∘ x) := by
  rw [Basis.det_apply,Basis.det_apply,RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  exact (partials_generic (L := L) b (x j) i).symm

variable {K E Ω ι : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    {C : V.X.Modules} {σ : V.X.functionField ≃+* Ω} (hσ : Compatible V σ)
    [Algebra K E] [Algebra E Ω] [Algebra K Ω] [IsScalarTower K E Ω]
    [IsScalarTower E (RingOf E f.s l) Ω] (hρ : ρ = algebraMap K E)
    [Fintype ι] [DecidableEq ι]

def CanonicalValues (σ : V.X.functionField ≃+* Ω) (b : Basis ι Ω (KaehlerDifferential K Ω))
    (φ : stalk C (supp V.fieldPoint) →ₗ[O (supp V.fieldPoint)] O (supp V.fieldPoint)) : Prop :=
  ∀ (U : V.X.Opens) [Nonempty U] (s : ι → Γ(V.X,U)),
    ∃ t : Γ(C,U), evalAt V.fieldPoint (φ (germ C t _ (field_mem U))) =
      b.det (D K Ω ∘ inField σ U ∘ s)

include hσ hρ in
set_option maxHeartbeats 850000 in
theorem canonical_values (hc : Canonical V.π C) (b₀ : Basis ι Ω (KaehlerDifferential K Ω)) :
    ∃ (b : Basis ι Ω (KaehlerDifferential K Ω))
      (φ : stalk C (supp V.fieldPoint) →ₗ[O (supp V.fieldPoint)] O (supp V.fieldPoint)),
      CanonicalValues σ b φ := by
  let y := supp V.fieldPoint
  let _ := (stalkConstants V y).toAlgebra
  let _ := (fromStalk σ y).toAlgebra
  have := stalk_tower σ hσ hρ y
  have := fraction_stalk σ y
  have := free_stalk V y
  let β := Module.Free.chooseBasis (O y) (KaehlerDifferential K (O y))
  let B := β.reindex ((genericFrame Ω β).indexEquiv b₀)
  obtain ⟨_,n,M,⟨d,hd⟩,hf,hw⟩ := hc
  have basis_at (z : V.X) : Nonempty (Basis (Fin n) (O z) (stalk M z)) := by
    obtain ⟨U,hu,s,h⟩ := hf z
    exact ⟨(h z hu).choose⟩
  let A := fun z => (basis_at z).some
  obtain ⟨w,t,ht⟩ := sheaf_determinant hw A
  obtain ⟨e,he⟩ := stalk_differentials d hd y (A y) B
  let e₀ : stalk M y ≃ₗ[O y] KaehlerDifferential K (O y) := e
  let b := (A y).map e₀
  let v := genericFrame Ω b
  let ρ' := v.indexEquiv b₀
  refine ⟨v.reindex ρ',t y,fun U _ s => ?_⟩
  let r := fun i => s (ρ' i)
  let q := fun i => V.X.presheaf.germ U y (field_mem U) (r i)
  let m : Fin n → Γ(M,U) := fun i => d.d (r i)
  let z : U := ⟨y,field_mem U⟩
  refine ⟨w.app U m,?_⟩
  have hh : evalAt V.fieldPoint = fromStalk σ y := by
    apply RingHom.ext
    intro x
    obtain ⟨W,hW,a,rfl⟩ := V.X.presheaf.exists_germ_eq x
    have : Nonempty W := ⟨⟨_,hW⟩⟩
    rw [fromStalk_germ]
    exact (hσ W hW a).symm
  have h₁ : (A y).det (germRows U z m) = b.det (D K (O y) ∘ q) := by
    rw [show b = (A y).map e₀ from rfl,Basis.det_map]
    apply congrArg (A y).det
    funext i
    apply e₀.eq_symm_apply.mpr
    exact (congrArg e₀ (stalkD_germ d y U (field_mem U) (r i)).symm).trans (he _)
  have h₂ : D K Ω ∘ algebraMap (O y) Ω ∘ q = (D K Ω ∘ inField σ U ∘ s) ∘ ρ' := by
    funext i
    exact congrArg (D K Ω) (fromStalk_germ σ (field_mem U) (r i))
  rw [hh,ht U z m,h₁,Basis.det_reindex,← h₂]
  exact field_det b q

end RPH.LogForm
