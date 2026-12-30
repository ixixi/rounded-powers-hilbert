module

public import RPH.OrderedGeometricProduct

@[expose] public section


/-! The open is a connected finite étale cover representing the indicated
functor. Its inclusion in the full generic fibre is principal and dense. -/
noncomputable section
open Polynomial
open scoped TensorProduct
namespace RPH.Ordered.Geometric
open Family
variable {d s m N : ℕ} {A T L : Type} [CommRing A] [Field T] [Field L]
  [Algebra T L] [Algebra A L] {D B : Type} [CommRing D] [CommRing B] [Algebra D B]
  {φ : D →+* ℂ} {x : Fin m → B}

def Chart (T L : Type) [Field T] [Field L] [Algebra T L] [Algebra A L]
    (a : Params s ℂ →+* A) (hd : d ≤ s) (r : Params s ℂ)
    (F : Rule (Params s ℂ) m) (w : Fin m → A) : Prop :=
  ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : IsIntegrallyClosed D)
    (B : Type) (_ : CommRing B) (_ : Nontrivial B) (_ : Algebra D B)
    (i : Params s ℂ →+* D) (y : A →+* B),
    Realizes T L a hd r y ∧ Square a i y (algebraMap D B) ∧ IsUnit (i r) ∧
    Models (fun ψ => F (ψ.comp i)) (y ∘ w) ∧ Algebra.Etale D B ∧ Module.Finite D B ∧
    ConnectedSpace (PrimeSpectrum B)

theorem Chart.closed [CharZero L] {a : Params s ℂ →+* A} {hd : d ≤ s} {r : Params s ℂ}
    {F : Rule (Params s ℂ) m} {w : Fin m → A} (h : Chart T L a hd r F w) :
    GeometricField.RelClosed T L := by
  obtain ⟨D,_,_,_,B,_,_,_,i,y,hr,_,_,_,_,_,hc⟩ := h
  exact (hr.criterion D).mpr hc

theorem Chart.integral [CharZero L] {a : Params s ℂ →+* A} {hd : d ≤ s} {r : Params s ℂ}
    {F : Rule (Params s ℂ) m} {w : Fin m → A} (h : Chart T L a hd r F w) :
    IsDomain (L ⊗[T] AlgebraicClosure T) := (GeometricField.generic_iff _).mpr h.closed

theorem regular_connected [Algebra.Etale D B] [Module.Finite D B] [Nontrivial B]
    {b : Bool} {p : D[X]} (hx : Models (regularRule b p m N) x)
    (hφ : Function.Injective φ) (ht : Traverses (regularRule b p m N) φ) :
    ConnectedSpace (PrimeSpectrum B) := by
  cases b
  · exact connected hx hφ ht (free_path_continuous hx)
  exact connected hx hφ ht (pair_path_continuous hx)

theorem generic_point [Algebra ℂ L] (z : Fin s → L) (hi : AlgebraicIndependent ℂ z)
    {K : Type} [Field K] [Algebra L K] [Algebra ℂ K] [IsScalarTower ℂ L K] (e : K ≃+* ℂ) :
    ∃ (κ : L →+* ℂ) (v : Fin s → K), AlgebraicIndependent ℂ v ∧
      (κ.comp (params z)) ∘ MvPolynomial.X = e ∘ v ∧
      ∀ c, (κ.comp (params z)) (MvPolynomial.C c) = e (algebraMap ℂ K c) := by
  let κ := e.toRingHom.comp (algebraMap L K)
  refine ⟨κ,algebraMap L K ∘ z,hi.map' (f := IsScalarTower.toAlgHom ℂ L K)
    (algebraMap L K).injective,funext fun j => congrArg κ (MvPolynomial.aeval_X z j),?_⟩
  intro c
  change κ (MvPolynomial.aeval z (MvPolynomial.C c)) = _
  rw [MvPolynomial.aeval_C]
  exact congrArg e (IsScalarTower.algebraMap_apply ℂ L K c).symm

end RPH.Ordered.Geometric
