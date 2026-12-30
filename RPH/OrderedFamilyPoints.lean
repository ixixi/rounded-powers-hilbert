module

public import RPH.OrderedFamilyTail
public import Mathlib.LinearAlgebra.TensorProduct.Basis

@[expose] public section


/-! Every geometric point admits an ordering with lifts. In the product
case a lift exists for each prescribed product separately. -/
noncomputable section
open Polynomial
open scoped TensorProduct
namespace RPH.Ordered.Family
variable {s N : ℕ} {R A K : Type} [CommRing R] [CommRing A] [Algebra R A]
  [Field K] [IsAlgClosed K] {p : R[X]} {ρ : Rˣ} {x : Fin s → A}

theorem geometric_point (φ : R →+* K) {n : ℕ} (hn : 0 < n)
    (h : Nonempty (Module.Basis (Fin n) R A)) : Nonempty (Fiber A φ) := by
  let _ := φ.toAlgebra
  let T := K ⊗[R] A
  let b := h.some.baseChange K
  have : Nontrivial T := ⟨b ⟨0,hn⟩,0,b.ne_zero _⟩
  have : Module.Finite K T := Module.Finite.of_basis b
  obtain ⟨I,hI⟩ := Ideal.exists_maximal T
  let j : T ⧸ I →ₐ[K] K := IsAlgClosed.lift
  let l := j.comp (Ideal.Quotient.mkₐ K I)
  let r : A →ₐ[R] T := Algebra.TensorProduct.includeRight
  let f := (l.restrictScalars R).comp r
  exact ⟨f.toRingHom,RingHom.ext f.commutes⟩

theorem free_surjective (hm : p.Monic) (hd : p.natDegree = s) (hs : p.Separable)
    (hc : IsUnit (p.eval 0)) (hn : 0 < N) (hN : IsUnit (N : R))
    (hx : Models (Free p s N) x) (φ : R →+* K) : Nonempty (Fiber A φ) := by
  have := φ.domain_nontrivial
  obtain ⟨B,_,_,_,y,hy,⟨b⟩,_⟩ := free hm hd hs hc hn hN
  obtain ⟨e,_⟩ := hy.iso hx
  exact geometric_point φ (by positivity : 0 < s.factorial * N ^ s) ⟨b.map e.toLinearEquiv⟩

theorem product_surjective (hm : p.Monic) (hd : p.natDegree = s+1)
    (hc : p.eval 0 = (-1 : R)^(s+1) * ρ.val ^ N) (hn : 0 < N) (hN : IsUnit (N : R))
    {y : Fin (s+1) → A} (hy : Models (Product p (s+1) N ρ) y) (φ : R →+* K) :
    Nonempty (Fiber A φ) := by
  have := φ.domain_nontrivial
  exact geometric_point φ (Nat.mul_pos (Nat.factorial_pos _) (pow_pos hn _))
    (product_basis hm hd hc hn hN hy)

theorem pair_surjective (hm : p.Monic) (hd : p.natDegree = s) (hs : p.Separable)
    (hp : IsUnit (p.eval 2)) (hm' : IsUnit (p.eval (-2))) (hn : 0 < N) (hN : IsUnit (N : R))
    (hx : Models (Pair p s N) x) (φ : R →+* K) : Nonempty (Fiber A φ) := by
  have := φ.domain_nontrivial
  obtain ⟨B,_,_,_,y,hy,⟨b⟩,_⟩ := pair hm hd hs hp hm' hn hN
  obtain ⟨e,_⟩ := hy.iso hx
  exact geometric_point φ (by positivity : 0 < s.factorial * 2 ^ s * N ^ s) ⟨b.map e.toLinearEquiv⟩

end RPH.Ordered.Family
