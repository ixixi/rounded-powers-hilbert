module

public import RPH.PoleStepEval

@[expose] public section


/-! An actual local multiple of the pole divisor belongs to its
arithmetic ideal near the same point of the generic fibre. -/
noncomputable section
open Filter Topology NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.ModelHeight RPH.ModelHeight.Fibre RPH.Projection RPH.Laurent RPH.LogForm
open RPH.DivisorOrder RPH.Series
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

namespace Pole
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper Family.ft
variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    {σ : V.X.functionField ≃+* Ω}
variable (N : Arithmetic V.π)
local notation "𝓘ξ" => sheaf (V.fieldPoint ≫ N.j) η

theorem lift (hσ : Compatible V σ) {U : V.X.Opens} [Nonempty U] {x : V.X} (hx : x ∈ U)
    (b q : Γ(V.X,U)) (he : inField σ U q = η * inField σ U b) :
    ∃ (T : N.Y.affineOpens) (_ : N.j x ∈ T.1) (ht : N.j ⁻¹ᵁ T.1 ≤ U) (d : Γ(N.Y,T.1)),
      d ∈ (𝓘ξ).ideal T ∧ ∀ z (hz : N.j z ∈ T.1),
        N.j.stalkMap z (N.Y.presheaf.germ T.1 _ hz d) = V.X.presheaf.germ U z (ht hz) b := by
  have := N.preimmersion
  obtain ⟨W,hW,hw,d,hd⟩ := lift_open N.j hx b
  obtain ⟨A,hA,_,t,ht⟩ := lift_open N.j hx q
  obtain ⟨T,ha,hT,hs⟩ := exists_isAffineOpen_mem_and_subset (X := N.Y)
    (x := N.j x) (U := W ⊓ A) ⟨hW,hA⟩
  let i : T ⟶ W := homOfLE (hs.trans inf_le_left)
  let j : T ⟶ A := homOfLE (hs.trans inf_le_right)
  let B := N.Y.presheaf.map i.op d
  let Q := N.Y.presheaf.map j.op t
  have h : N.j ⁻¹ᵁ T ≤ U := fun _ h => hw (i.le h)
  have hB (z) (hz : N.j z ∈ T) :
      N.j.stalkMap z (N.Y.presheaf.germ T _ hz B) = V.X.presheaf.germ U z (h hz) b := by
    unfold B
    rw [N.Y.presheaf.germ_res_apply]
    exact hd _ _
  refine ⟨⟨T,ha⟩,hT,h,B,?_,hB⟩
  have : Nonempty (N.j ⁻¹ᵁ T) := ⟨⟨x,hT⟩⟩
  have hm : supp (V.fieldPoint ≫ N.j) ∈ T := Cover.field_mem (N.j ⁻¹ᵁ T)
  change B ∈ (if e : supp (V.fieldPoint ≫ N.j) ∈ T then
    den (scalar (evalAt (V.fieldPoint ≫ N.j)) T e) η else ⊤)
  rw [dite_eq_left hm]
  refine ⟨Q,?_⟩
  change scalar (evalAt (V.fieldPoint ≫ N.j)) T hm B * η =
    scalar (evalAt (V.fieldPoint ≫ N.j)) T hm Q
  have H := hB x hT
  have H' : N.j.stalkMap x (N.Y.presheaf.germ T _ hT Q) = V.X.presheaf.germ U x hx q := by
    unfold Q
    rw [N.Y.presheaf.germ_res_apply]
    exact ht _ _
  rw [N.j.germ_stalkMap_apply] at H H'
  rw [field_app N hσ,field_app N hσ,← fromStalk_germ σ (U := N.j ⁻¹ᵁ T) (y := x) hT,
    ← fromStalk_germ σ (U := N.j ⁻¹ᵁ T) (y := x) hT,H,H',fromStalk_germ,fromStalk_germ,
    he,mul_comm]

theorem bound_near (hσ : Compatible V σ) {U : V.X.Opens} [Nonempty U] {a : V.X} (ha : a ∈ U)
    (b q : Γ(V.X,U)) (he : inField σ U q = η * inField σ U b) :
    ∃ T : N.Y.Opens, N.j a ∈ T ∧
      ∀ (x : Pt V.π K) (v : FinitePlace K) (y : sp (Ov v.maximalIdeal) ⟶ N.Y)
        (hy : N.Extends x v y), supp y ∈ T →
        ∀ h : supp x.val ∈ U, v (scalar (evalAt x.val) U h b) ≤ size hy 𝓘ξ := by
  obtain ⟨T,hT,_,d,hd,h⟩ := lift N hσ ha b q he
  refine ⟨T.1,hT,fun x v y hy hz hx => ?_⟩
  have hm : N.Y.presheaf.germ T.1 _ hz d ∈ idealAt 𝓘ξ (supp y) := by
    rw [ideal_on_affine 𝓘ξ T hz]
    exact Ideal.mem_map_of_mem _ hd
  have hh := le_size hy 𝓘ξ hm
  rw [centre_germ hy T.1 hz d,h] at hh
  exact hh

end Pole
end RPH.ModelHeight
