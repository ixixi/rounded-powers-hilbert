module

public import RPH.OrderedSmallFieldReduction
public import RPH.OrderedGeometricPrescribed

@[expose] public section


/-! All coefficient tuples are the actual elementary symmetric functions.
The forbidden factors are certified nonzero at the same complex point. -/
noncomputable section
namespace RPH.Ordered.SmallField
open Geometric FreeClosure Coordinate ClosedFibres
attribute [local instance 2000] chartAlgebra
variable {s d N : ℕ} {l : ℂˣ}

def Realized (hd : d ≤ s) (x : Fin s → A s) (z : Fin s → F s)
    (l ρ : ℂˣ) (N : ℕ) (a b : Bool) : Prop :=
  ∃ κ : F s →+* ℂ, AtPoint hd z κ l ρ N a b ∧
    Reduction (IntermediateField.adjoin ℂ (Set.range (z ∘ Fin.castLE hd))) (F s)
      (params x) hd (avoid b (equation s N ρ a)) (κ.comp (params z))

set_option maxHeartbeats 900000 in
theorem ordinary_data (b : Bool) (hd : d ≤ s+1) (hl : l^N = -1)
    (w : Fin (s+1) → F (s+1)) (he : emb (s+1) ∘ (project b N ∘ Y) = w)
    (hi : AlgebraicIndependent ℂ (topE (s+1) w)) :
    Realized hd (topE (s+1) (project b N ∘ @Y (s+1))) (topE (s+1) w) l 1 N false b := by
  let x := topE (s+1) (project b N ∘ @Y (s+1))
  let z := topE (s+1) w
  have he' : algebraMap (A (s+1)) (F (s+1)) ∘ x = z := by
    exact (topE_map (d := s+1) (emb (s+1)) (project b N ∘ @Y (s+1))).trans
      (congrArg (topE (s+1)) he)
  obtain ⟨e⟩ := complex_point (s+1)
  obtain ⟨κ,v,hv,hv',_⟩ := generic_point z hi e
  have hr : avoid b (ordinary (s+1)) ≠ 0 := by
    apply avoid_ne (p := ordinary (s+1)) b (Joint.shape (Nat.succ_pos s) _).1 (κ.comp (params z))
    rw [ordinary_image,hv']
    obtain ⟨hsep,hz,hp,hm⟩ := ordinary_points e v hv
    refine ⟨hsep,?_⟩
    cases b
    · exact isUnit_iff_ne_zero.mpr hz
    exact ⟨isUnit_iff_ne_zero.mpr hp,isUnit_iff_ne_zero.mpr hm⟩
  exact ⟨κ,reduction hd (Nat.succ_pos s) x z he' hi κ hl 1 false b hr⟩

set_option maxHeartbeats 900000 in
theorem product_data (hd : d ≤ s+1) (hn : 0 < N) (hl : l^N = -1) (ρ : ℂˣ) :
    Realized hd (topE (s+1) (prodVars (s+1) N ρ))
      (topE (s+1) (StandardSums.product (s+1) N ↑(ρ^N))) l ρ N true false := by
  let x := topE (s+1) (prodVars (s+1) N ρ)
  let z := topE (s+1) (StandardSums.product (s+1) N ↑(ρ^N))
  have hi : AlgebraicIndependent ℂ z := Dominance.dom_product hn le_rfl _
  have he : algebraMap (A (s+1)) (F (s+1)) ∘ x = z := by
    exact (topE_map (d := s+1) (emb (s+1)) (prodVars (s+1) N ρ)).trans
      (congrArg (topE (s+1)) (FreeClosure.product_map _ _ _))
  obtain ⟨e⟩ := complex_point (s+1)
  obtain ⟨κ,v,hv,hv',hc⟩ := generic_point z hi e
  have hr : avoid false (fixed (s+1) ↑(ρ^N)) ≠ 0 := by
    apply avoid_ne (p := fixed (s+1) ↑(ρ^N)) false
      (Joint.shape (Nat.succ_pos (s+1)) _).1 (κ.comp (params z))
    constructor
    · rw [fixed_image,hv',hc]
      exact product_points e v hv (ρ^N).ne_zero
    change IsUnit (((fixed (s+1) ↑(ρ^N)).map (κ.comp (params z))).eval 0)
    rw [← map_zero (κ.comp (params z)),Polynomial.eval_map_apply,fixed_zero]
    exact ((ρ^N).isUnit.map MvPolynomial.C).map _
  exact ⟨κ,reduction hd (Nat.succ_pos s) x z he hi κ hl ρ true false hr⟩

end RPH.Ordered.SmallField
