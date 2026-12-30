module

public import RPH.OrderedSmallFieldPoint

@[expose] public section


/-! Construct the comparison and the geometric open with the same initial
coefficient map, its algebraic closure and its complex embedding. -/
noncomputable section
namespace RPH.Ordered.SmallField
open Geometric MvPolynomial
variable {d s N : ℕ} {A L : Type} [CommRing A] [IsDomain A] [Field L]
  [Algebra ℂ A] [Algebra ℂ L] [Algebra A L] [IsScalarTower ℂ A L]
  [IsFractionRing A L]

theorem reduction (hd : d ≤ s) (hs : 0 < s) (x : Fin s → A) (z : Fin s → L)
    (hx : (algebraMap A L) ∘ x = z) (hi : AlgebraicIndependent ℂ z)
    (κ : L →+* ℂ) {l : ℂˣ} (hl : l^N = -1) (ρ : ℂˣ) (a b : Bool)
    (hr : avoid b (equation s N ρ a) ≠ 0) :
    AtPoint hd z κ l ρ N a b ∧
    Reduction (IntermediateField.adjoin ℂ (Set.range (z ∘ Fin.castLE hd))) L
      (params x) hd (avoid b (equation s N ρ a)) (κ.comp (params z)) := by
  have h := at_point hd hs z hi κ hl ρ a b hr
  refine ⟨h,?_⟩
  obtain ⟨j,σ,hj,hj',_,he,_⟩ := h
  have ha : (algebraMap A L).comp (params x) = params z := by
    rw [← hx]
    exact congrArg AlgHom.toRingHom (FreeClosure.mapped_eval (IsScalarTower.toAlgHom ℂ A L) x)
  have hm : Function.Injective (params x) := by
    apply Function.Injective.of_comp (f := algebraMap A L)
    exact show Function.Injective ((algebraMap A L).comp (params x)) by rw [ha]; exact hi
  refine reduction_aux _ hm hd _ hr _ (κ.injective.comp
    (show Function.Injective (params z) from hi)) j hj ?_ σ he
  rw [← RingHom.comp_assoc,ha,hj']
  apply MvPolynomial.ringHom_ext <;> intro i <;> simp [first,params]

end RPH.Ordered.SmallField
