module

public import RPH.OrderedGeometricLift

@[expose] public section


/-! The three torus charts over the original coefficient ring. -/
noncomputable section
open Polynomial
namespace RPH.Ordered.Geometric
open Family FreeClosure
variable {s N : ℕ} {B : Type} [CommRing B] {l : ℂˣ}

def regularRule (b : Bool) (p : B[X]) (s N : ℕ) : Rule B s :=
  fun φ z => if b then Pair p s N φ z else Free p s N φ z

def params (v : Fin s → B) [Algebra ℂ B] : Params s ℂ →+* B :=
  (MvPolynomial.aeval v).toRingHom

theorem params_C [Algebra ℂ B] (v : Fin s → B) :
    (params v).comp MvPolynomial.C = algebraMap ℂ B :=
  RingHom.ext fun _ => MvPolynomial.aeval_C _ _

theorem ordinary_presented (b : Bool) (hn : 0 < N) (hl : l^N = -1) (s : ℕ) :
    Presented (params (topE s (project b N ∘ @Y s))) (regularRule b (ordinary s) s N)
      (scaled l Y) := by
  refine present (b := b) (N := N) (ordinary_coeff s) ?_ ?_
    (fun _ _ φ z _ hu => units_lift (φ.comp MvPolynomial.C) l z hu) (params_C _)
  · intro B _ f
    have h := root_factor (v := @Y s) (b := b) hl (ordinary_factor (project b N ∘ @Y s))
      f (Equiv.refl _)
    cases b
    · exact h
    · exact (pair_ring hn).mpr ⟨fun i => ((cunit _ l * Y i).isUnit.map f),h⟩
  intro B _ φ z hz
  cases b
  · exact hz
  · exact ((pair_ring hn).mp hz).2

def fullProduct (s : ℕ) (l ρ : ℂˣ) : (Params s ℂ)ˣ :=
  Units.map MvPolynomial.C.toMonoidHom (l ^ (s+1) * ρ)

theorem product_presented (hl : l^N = -1) (ρ : ℂˣ) (e : Fin (s+1) ≃ Index s) :
    Presented (params (topE s (prodVars s N ρ)))
      (Product (fixed s ↑(ρ^N)) (s+1) N (fullProduct s l ρ)) (scaled l (lifted s ρ) ∘ e) := by
  refine present (b := false) (N := N) (fixed_coeff s ↑(ρ^N)) ?_ (fun _ _ _ _ h => h.1)
    (fun _ _ φ z h hu => fixed_lift (φ.comp MvPolynomial.C) l ρ e z hu h.2) (params_C _)
  intro B _ f
  have hp := prescribed_product ρ N (lifted s ρ) (fill_product _ _)
  have hf := fixed_factor (prodVars s N ρ) hp
  refine ⟨root_factor (v := lifted s ρ) (b := false) hl hf f e,?_⟩
  change ∏ i, f (scaled l (lifted s ρ) (e i)) =
    f (MvPolynomial.aeval (R := ℂ) (topE s (prodVars s N ρ)) (MvPolynomial.C ↑(l^(s+1)*ρ)))
  rw [← map_prod,scaled_prod,MvPolynomial.aeval_C]

end RPH.Ordered.Geometric
