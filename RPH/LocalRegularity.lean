module

public import RPH.LocalProjection
public import RPH.ConstantFields
public import RPH.ProjectionChange

@[expose] public section


/-! Rational quotient maps and translated Laurent charts for a general
sequence of centres. -/
noncomputable section
open scoped Classical
open Matrix MvPolynomial Multiplicative
namespace RPH
variable {k d l : ℕ} {K L : Type} [Field K] [Field L]

namespace Image
variable [NumberField K] {a : ℕ → Fin k → ℝ} (f : LocalFrame a K)
    (π : (Fin k → K) →ₗ[K] (Fin d → K)) (c N : ℕ)

def coordinatesAt (ι : K →+* L) (i : Fin d) : functionsAtTorus f.s L :=
  laurent f.support (fun u => ι (f.projected π c u i)) N

/-- Base change of the Laurent tuple to an arbitrary extension of the coefficients. -/
def overFieldAt (ι : K →+* L) (i : Fin d) : Functions f.s L := (coordinatesAt f π c N ι i).val

end Image

namespace Constants
theorem map_pullbackAt [NumberField K] {k : ℕ} {a : ℕ → Fin k → ℝ} (f : LocalFrame a K)
    (π : (Fin k → K) →ₗ[K] (Fin d → K)) (c N : ℕ) :
    (fun i => changeField f.s f.incl.toRingHom (Image.overFieldAt f π c N (RingHom.id K) i)) =
      f.pullback π c N := by
  funext i
  simp only [Image.overFieldAt, Image.coordinatesAt, Image.laurent_generic, LocalFrame.pullback,
    map_sum, map_mul, map_prod, change_scalar, map_zpow₀, map_pow, RingHom.id_apply]
  change (∑ u ∈ f.support, algebraMap ℂ _ (f.incl (f.projected π c u i)) *
    ∏ j, (changeField f.s f.incl.toRingHom (pol (X j)) ^ N) ^ u j) = _
  simp only [change_pol, map_X]

end Constants

namespace ProjectionChange
variable [NumberField K] {a : ℕ → Fin k → ℝ} (f : LocalFrame a K)

theorem changesAt (π : (Fin k → K) →ₗ[K] (Fin d → K))
    (ρ : (Fin k → K) →ₗ[K] (Fin l → K)) (hπ : Function.Surjective π)
    (hρ : Function.Surjective ρ) (hker : π.ker = ρ.ker) (c N : ℕ) :
    ∃ A : Matrix (Fin l) (Fin d) ℂ, Function.Surjective A.mulVec ∧
      transforms A (f.pullback π c N) (f.pullback ρ c N) := by
  obtain ⟨A,hA,h⟩ := factor π ρ hπ hρ hker
  let B := LinearMap.toMatrix' A
  have hB : Function.Surjective B.mulVec := by
    intro y
    obtain ⟨x,rfl⟩ := hA y
    exact ⟨x,LinearMap.toMatrix'_mulVec A x⟩
  obtain ⟨C,hC⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hB
  refine ⟨B.map f.incl, Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
    ⟨C.map f.incl,by rw [← Matrix.map_mul,hC]; simp⟩,?_⟩
  have he (v) : f.projected ρ c v = B.mulVec (f.projected π c v) := by
    rw [LinearMap.toMatrix'_mulVec]
    unfold LocalFrame.projected
    split
    · exact (h _).symm
    · exact (map_zero A).symm
  intro i
  unfold LocalFrame.pullback
  simp_rw [he, Matrix.mulVec, dotProduct, map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_assoc]

theorem regularAt (π : (Fin k → K) →ₗ[K] (Fin d → K))
    (ρ : (Fin k → K) →ₗ[K] (Fin l → K)) (hπ : Function.Surjective π)
    (hρ : Function.Surjective ρ) (hker : π.ker = ρ.ker) (c N : ℕ)
    (h : RegularMap (f.pullback π c N)) : RegularMap (f.pullback ρ c N) := by
  obtain ⟨_,hA,h₁⟩ := changesAt f π ρ hπ hρ hker c N
  obtain ⟨_,_,h₂⟩ := changesAt f ρ π hρ hπ hker.symm c N
  refine ⟨independent h₁ hA h.1,?_⟩
  dsimp only
  rw [(span_le h₁).antisymm (span_le h₂)]
  exact h.2

end ProjectionChange

variable [NumberField K] {a : ℕ → Fin k → ℝ} (f : LocalFrame a K)
namespace GeometricField
open Projection
theorem one_projectionAt (c : ℕ) (P : Split (f.W c) d l) :
    f.GoodAt c ↔ Geometric (f.pullback P.π c) := by
  refine ⟨fun h => h _ _ P.onto P.rational P.kernel, ?_⟩
  intro h _ ρ hρ _ hker n hn
  exact ProjectionChange.regularAt f P.π ρ P.onto hρ (P.kernel.trans hker.symm) c n (h n hn)

end GeometricField

namespace LocalFrame
/-- Integral points in the translated image, allowing arbitrary values for
all the free affine coordinates. A torus point is a character of its lattice. -/
def imageSet (π : (Fin k → K) →ₗ[K] (Fin d → K)) (c N : ℕ) (b : Fin d → K) :
    Set (Fin k → ℤ) :=
  {x | ∃ t : Multiplicative (Fin f.s → ℤ) →* Kˣ,
    π (fun j => (x j : K)) =
      b + ∑ u ∈ f.support, ((t (ofAdd u) : K) ^ N) • f.projected π c u}

theorem progression_mem (π : (Fin k → K) →ₗ[K] (Fin d → K))
    (c N : ℕ) (z : ℕ → Fin k → ℤ) (n : ℕ) :
    z (f.M*(n*N)+c) ∈ f.imageSet π c N (f.shift π c z (n*N)) := by
  refine ⟨f.g ^ n, ?_⟩
  rw [shift]
  simp only [MonoidHom.pow_apply, Units.val_pow_eq_pow_val, ← pow_mul]
  exact (sub_add_cancel _ (f.projectedValue π c (n*N))).symm

end LocalFrame
end RPH
