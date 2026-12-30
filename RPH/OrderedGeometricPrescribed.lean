module

public import RPH.OrderedGeometricOrdinary

@[expose] public section


/-! The fixed-product case of the geometric comparison. -/
noncomputable section
namespace RPH.Ordered.Geometric
open Family FreeClosure Coordinate ClosedFibres
attribute [local instance 2000] chartAlgebra
variable {s d N : ℕ} {l : ℂˣ}

set_option maxHeartbeats 900000 in
theorem product_chart (hd : d ≤ s) (hn : 0 < N) (hl : l^N = -1) (ρ : ℂˣ)
    (idx : Fin (s+2) ≃ Index (s+1)) :
    Chart (IntermediateField.adjoin ℂ (Set.range
      (topE d (StandardSums.product (s+1) N ↑(ρ^N))))) (F (s+1))
      (params (topE (s+1) (prodVars (s+1) N ρ))) (hd.trans (Nat.le_succ _))
      (avoid false (fixed (s+1) ↑(ρ^N))) (Product (fixed (s+1) ↑(ρ^N)) (s+2) N
        (fullProduct (s+1) l ρ)) (scaled l (lifted (s+1) ρ) ∘ idx) := by
  let x := topE (s+1) (prodVars (s+1) N ρ)
  let z := topE (s+1) (StandardSums.product (s+1) N ↑(ρ^N))
  have hi : AlgebraicIndependent ℂ z := Dominance.dom_product hn le_rfl _
  have he : algebraMap (A (s+1)) (F (s+1)) ∘ x = z := by
    change emb _ ∘ topE (s+1) (prodVars (s+1) N ρ) = z
    rw [topE_map,FreeClosure.product_map]
  obtain ⟨e⟩ := complex_point (s+1)
  obtain ⟨κ,v,hv,hv',hc⟩ := generic_point z hi e
  have hr : avoid false (fixed (s+1) ↑(ρ^N)) ≠ 0 := by
    apply avoid_ne (p := fixed (s+1) ↑(ρ^N)) false (Joint.shape (Nat.succ_pos (s+1)) _).1 (κ.comp (params z))
    constructor
    · rw [fixed_image,hv',hc]
      exact product_points e v hv (ρ^N).ne_zero
    change IsUnit (((fixed (s+1) ↑(ρ^N)).map (κ.comp (params z))).eval 0)
    rw [← map_zero (κ.comp (params z)),Polynomial.eval_map_apply,fixed_zero]
    exact ((ρ^N).isUnit.map MvPolynomial.C).map _
  obtain ⟨D,_,_,_,B,_,_,_,i,u,φ,hreal,hsq,hu,hφ,hφi,hAllow⟩ :=
    (RPH.Ordered.SmallField.reduction (hd.trans (Nat.le_succ _)) (Nat.succ_pos s)
      x z he hi κ hl ρ true false hr).2
  have : CharZero D := φ.charZero
  obtain ⟨hx,het,hfin⟩ := prescribed_etale hn hl ρ idx hsq hu
  have ht := product_travel hd hn l ρ hAllow v hv e
    (by rw [hφi]; exact hv') (by rw [hφi]; exact hc _)
  exact ⟨D,inferInstance,inferInstance,inferInstance,B,inferInstance,inferInstance,inferInstance,
    i,u,hreal,hsq,hu,hx.congr (fun _ _ ψ y => product_map N l ρ ψ y),het,hfin,
    connected hx hφ ht (product_path_continuous hx)⟩

theorem product_closed (hd : d ≤ s) (hn : 0 < N) (ρ : ℂˣ) :
    Closed (topE d (StandardSums.product (s+1) N ↑(ρ^N))) := by
  obtain ⟨l,hl⟩ := unit_root hn (-1)
  let idx : Fin (s+2) ≃ Index (s+1) := Fintype.equivOfCardEq (by simp [Index])
  exact closed_of_rel (product_chart hd hn hl ρ idx).closed

end RPH.Ordered.Geometric
