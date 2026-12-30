module

public import RPH.LogNeighbours
public import RPH.LogTensor

@[expose] public section


/-! A single section cutting out the divisor gives the boundary factor
in the generic value of each local frame. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta Module
open RPH.Projection RPH.ModelHeight RPH.Laurent RPH.Series RPH.ModelHeight.Fibre
open RPH.ModelHeight.Cover
open scoped Classical nonZeroDivisors
namespace RPH.LogForm
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    {B : V.X.Modules} {σ : V.X.functionField ≃+* Ω} (hσ : Compatible V σ)

def CutValues (σ : V.X.functionField ≃+* Ω) (ψ : StalkCoordinates B) (β : Ω) : Prop :=
  ∀ (y : V.X) (δ : O y), idealAt V.D y = Ideal.span {δ} →
    ∃ (U : V.X.Opens) (_ : Nonempty U) (_ : y ∈ U) (u : Γ(B,U)) (a : O y),
      β = fromStalk σ y (δ * a) * value ψ u V.fieldPoint (field_mem U)

include hσ in
theorem cut_values (h : LineOf V.D B) :
    ∃ (ψ : StalkCoordinates B) (β : Ω), β ≠ 0 ∧ CutValues σ ψ β := by
  obtain ⟨_,s,hs⟩ := h
  choose ψ hp hn using hs
  have ht : Nonempty (⊤ : V.X.Opens) := ⟨⟨supp V.fieldPoint,trivial⟩⟩
  refine ⟨ψ,value ψ s V.fieldPoint trivial,?_,fun y δ hd => ?_⟩
  · change evalAt V.fieldPoint (ψ _ (germ B s _ trivial)) ≠ 0
    exact (map_ne_zero_iff _ (eval_bijective hσ).injective).mpr
      (nonZeroDivisors.ne_zero (hn _))
  obtain ⟨U,hu,t,he⟩ := B.presheaf.exists_germ_eq ((ψ y).symm 1)
  change germ B t y hu = (ψ y).symm 1 at he
  have : Nonempty U := ⟨⟨_,hu⟩⟩
  have gt : Generates B t y hu := by
    apply eq_top_iff.mpr
    intro v _
    apply Submodule.mem_span_singleton.mpr
    refine ⟨ψ y v,?_⟩
    apply (ψ y).injective
    erw [map_smul,he,LinearEquiv.apply_symm_apply,smul_eq_mul,mul_one]
  obtain ⟨r,hr,hv⟩ := section_at hσ ψ y t s hu trivial gt
  have he' : ψ y (germ B s y trivial) = r := by
    rw [hr,map_smul]
    erw [he,LinearEquiv.apply_symm_apply,smul_eq_mul,mul_one]
  have hh : r ∈ Ideal.span {δ} := by
    rw [← hd,hp,he']
    exact Ideal.subset_span rfl
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp hh
  exact ⟨U,this,hu,t,a,by rw [← ha]; exact hv⟩

end RPH.LogForm
