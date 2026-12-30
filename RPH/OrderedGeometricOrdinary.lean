module

public import RPH.OrderedSmallFieldReduction
public import RPH.OrderedGeometricChart

@[expose] public section


/-! The unrestricted and reciprocal cases of the geometric comparison. -/
noncomputable section
namespace RPH.Ordered.Geometric
open Family FreeClosure Coordinate ClosedFibres
attribute [local instance 2000] chartAlgebra
variable {s d N : ℕ} {l : ℂˣ}

set_option maxHeartbeats 900000 in
theorem ordinary_chart (b : Bool) (hd : d ≤ s) (hs : 2 ≤ s+1) (hn : 0 < N) (hl : l^N = -1)
    (w : Fin (s+1) → F (s+1)) (he : emb (s+1) ∘ (project b N ∘ Y) = w)
    (hi : AlgebraicIndependent ℂ (topE (s+1) w)) :
    Chart (IntermediateField.adjoin ℂ (Set.range (topE d w))) (F (s+1))
      (params (topE (s+1) (project b N ∘ @Y (s+1)))) (hd.trans (Nat.le_succ _))
      (avoid b (ordinary (s+1))) (regularRule b (ordinary (s+1)) (s+1) N) (scaled l Y) := by
  let x := topE (s+1) (project b N ∘ @Y (s+1))
  let z := topE (s+1) w
  have he' : algebraMap (A (s+1)) (F (s+1)) ∘ x = z := by
    change emb _ ∘ topE (s+1) (project b N ∘ Y) = z
    rw [topE_map,he]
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
  obtain ⟨D,_,_,_,B,_,_,_,i,u,φ,hreal,hsq,hu,hφ,hφi,hAllow⟩ :=
    (RPH.Ordered.SmallField.reduction (hd.trans (Nat.le_succ _)) (Nat.succ_pos s)
      x z he' hi κ hl 1 false b hr).2
  have : CharZero D := φ.charZero
  obtain ⟨hx,het,hfin⟩ := regular_etale b (Nat.succ_pos s) hn hl hsq hu
  have ht := ordinary_travel hd b hs hn hAllow v hv e (by rw [hφi]; exact hv')
  exact ⟨D,inferInstance,inferInstance,inferInstance,B,inferInstance,inferInstance,inferInstance,
    i,u,hreal,hsq,hu,hx.congr (fun _ _ ψ y => regular_map b N ψ y),het,hfin,
    regular_connected hx hφ ht⟩

theorem closed_of_rel {s d : ℕ} {x : Fin d → F s}
    (h : GeometricField.RelClosed (IntermediateField.adjoin ℂ (Set.range x)) (F s)) :
    Closed x := by
  intro y hy
  obtain ⟨z,rfl⟩ := h y hy
  exact z.property

theorem ordinary_closed (b : Bool) (hd : d ≤ s) (hs : 2 ≤ s+1) (hn : 0 < N)
    (w : Fin (s+1) → F (s+1)) (he : emb (s+1) ∘ (project b N ∘ Y) = w)
    (hi : AlgebraicIndependent ℂ (topE (s+1) w)) : Closed (topE d w) := by
  obtain ⟨l,hl⟩ := unit_root hn (-1)
  exact closed_of_rel (ordinary_chart b hd hs hn hl w he hi).closed

end RPH.Ordered.Geometric
