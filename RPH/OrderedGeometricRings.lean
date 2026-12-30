module

public import RPH.OrderedGeometricChart

@[expose] public section


/-! Keep the same coordinate algebra through the three steps:
localize the source over the generic point, extend scalars,
and invert the equation defining the simple, unmarked locus. -/
noncomputable section
open scoped TensorProduct
namespace RPH.Ordered.Geometric
open Family
variable {d s m : ℕ} {A T L : Type} [CommRing A] [Field T] [Field L]
  [Algebra T L] [Algebra A L]

theorem Chart.rings {a : Params s ℂ →+* A} {hd : d ≤ s} {r : Params s ℂ}
    {F : Rule (Params s ℂ) m} {w : Fin m → A} (h : Chart T L a hd r F w) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra R L) (_ : IsFractionRing R L)
      (_ : Algebra T R) (_ : IsScalarTower T R L) (u : A →+* R) (j : Params d ℂ →+* T)
      (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : IsIntegrallyClosed D) (i : Params s ℂ →+* D)
      (B : Type) (_ : CommRing B) (_ : Algebra D B) (_ : Algebra (R ⊗[T] AlgebraicClosure T) B),
      let g := algebraMap (R ⊗[T] AlgebraicClosure T) B
      let y := g.comp ((algebraMap R (R ⊗[T] AlgebraicClosure T)).comp u)
      (algebraMap R L).comp u = algebraMap A L ∧
      Square (a.comp (first hd)) j u (algebraMap T R) ∧
      u (a r) ≠ 0 ∧ IsLocalization.Away (algebraMap R (R ⊗[T] AlgebraicClosure T) (u (a r))) B ∧
      Square a i y (algebraMap D B) ∧ IsUnit (i r) ∧ Models (fun ψ => F (ψ.comp i)) (y ∘ w) ∧
      Algebra.Etale D B ∧ Module.Finite D B ∧ ConnectedSpace (PrimeSpectrum B) ∧
      Function.Injective g ∧ IsDomain B ∧ IsDomain (R ⊗[T] AlgebraicClosure T) := by
  obtain ⟨D,_,_,_,B,_,_,_,i,y,hr,hs,hu,hx,het,hfin,hc⟩ := h
  obtain ⟨R,_,_,_,_,_,_,u,j,_,he,hq,hn,hl,rfl⟩ := hr
  exact ⟨R,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,u,j,
    D,inferInstance,inferInstance,inferInstance,i,B,inferInstance,inferInstance,inferInstance,
    he,hq,hn,hl,hs,hu,hx,het,hfin,hc,open_injective T R _ _ hn B,connected_etale D B,
    connected_open T R _ _ hn B D⟩

end RPH.Ordered.Geometric
