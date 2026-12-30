module

public import RPH.OrderedGeometricTravel

@[expose] public section


/-! Along the fixed-product line the last coefficient is transported
by the same map on constants as the prescribed product of the lifts. -/
noncomputable section
open Polynomial
open scoped unitInterval
namespace RPH.Ordered.Geometric
open Family
variable {D : Type} [CommRing D] {K : Type} [Field K] [Algebra ℂ K]
  {s d N : ℕ} {φ : D →+* ℂ} {i : Params (s+1) ℂ →+* D} {hd : d ≤ s+1}

theorem product_travel (hd' : d ≤ s) (hn : 0 < N) (l ρ : ℂˣ)
    (ha : Allows hd (avoid false (fixed (s+1) ↑(ρ^N))) i φ)
    (v : Fin (s+1) → K) (hi : AlgebraicIndependent ℂ v) (e : K ≃+* ℂ)
    (hv : (φ.comp i) ∘ MvPolynomial.X = e ∘ v)
    (hc : (φ.comp i) (MvPolynomial.C ↑(ρ^N)) = e (algebraMap ℂ K ↑(ρ^N))) :
    Traverses (Product ((fixed (s+1) ↑(ρ^N)).map i) (s+2) N
      (Units.map i.toMonoidHom (fullProduct (s+1) l ρ))) φ := by
  apply travel (F := Product (fixed (s+1) ↑(ρ^N)) (s+2) N (fullProduct (s+1) l ρ)) hd' ha
    (Joint.shape (Nat.succ_pos (s+1)) _).1 (product_map N l ρ) (e ∘ v) hv
  intro a z h1 h2
  have hp : (fixed (s+1) ↑(ρ^N)).map (φ.comp i) =
      Groups.monicFamily (Fin.snoc (e ∘ v) (e (algebraMap ℂ K ↑(ρ^N)))) := by
    rw [fixed_image,hv,hc]
  have hq (w : Fin (s+1) → ℂ) : (fixed (s+1) ↑(ρ^N)).map (point (φ.comp i) w) =
      Groups.monicFamily (Fin.snoc w (e (algebraMap ℂ K ↑(ρ^N)))) := by
    rw [fixed_image,point,MvPolynomial.eval₂Hom_C,← hc]
    have h : MvPolynomial.eval₂Hom ((φ.comp i).comp MvPolynomial.C) w ∘ MvPolynomial.X = w :=
      funext fun j => MvPolynomial.eval₂Hom_X' _ _ j
    rw [h]; rfl
  obtain ⟨w,y,hw,hy,h0,h1',hy0,hy1,hpre,hprod,H⟩ :=
    product_between hn v hi e ↑(ρ^N) (ρ^N).ne_zero a z
      (hp.symm.trans h1.1) (hp.symm.trans h2.1) (h1.2.trans h2.2.symm)
  refine ⟨w,y,hw,hy,h0,h1',hy0,hy1,hpre,fun u => ?_⟩
  obtain ⟨hsep,hz,_,he⟩ := H u
  rw [hq]
  refine ⟨⟨hsep,isUnit_iff_ne_zero.mpr hz⟩,(hq _).trans he,(hprod u).trans (h1.2.trans ?_)⟩
  exact (MvPolynomial.eval₂Hom_C ((φ.comp i).comp MvPolynomial.C) (w u)
    (↑(l^(s+2)*ρ) : ℂ)).symm

end RPH.Ordered.Geometric
