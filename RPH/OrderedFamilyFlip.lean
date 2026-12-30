module

public import RPH.OrderedFamilyAction

@[expose] public section


/-! The involutions interchanging the two quadratic lifts over the
coefficient ring. Inversion is only applied to units. -/
noncomputable section
open Polynomial
namespace RPH.Ordered.Family
variable {s N : ℕ} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] {x : Fin s → A} {p : R[X]} {φ : R →+* B} {z : Fin s → B}

theorem pair_ring (hn : 0 < N) : Pair p s N φ z ↔ (∀ i, IsUnit (z i)) ∧
    Orders p s φ (fun i => z i ^ N + Ring.inverse (z i ^ N)) := by
  constructor
  · rintro ⟨w,hw,h⟩
    have hu : ∀ i, IsUnit (z i ^ N) := reciprocal_unit h
    refine ⟨fun i => (isUnit_pow_iff hn.ne').mp (hu i),?_⟩
    suffices w = fun i => z i ^ N + Ring.inverse (z i ^ N) by rw [← this]; exact hw
    funext i
    apply (hu i).mul_right_cancel
    have he : (z i ^ N)^2 + (-(w i) * (z i ^ N) + 1) = 0 := h i
    rw [add_mul,Ring.inverse_mul_cancel _ (hu i)]
    linear_combination -he
  · rintro ⟨hu,h⟩
    refine ⟨_,h,fun i => ?_⟩
    dsimp
    rw [neg_mul,add_mul,Ring.inverse_mul_cancel _ ((hu i).pow N)]
    ring

def reflect (b : Fin s → Bool) (z : Fin s → B) (i : Fin s) :=
  if b i then Ring.inverse (z i) else z i

theorem pair_reflect (hn : 0 < N) (b : Fin s → Bool)
    (h : Pair p s N φ z) : Pair p s N φ (reflect b z) := by
  obtain ⟨hu,hw⟩ := (pair_ring hn).mp h
  apply (pair_ring hn).mpr
  constructor
  · intro i
    unfold reflect
    split
    · exact isUnit_iff_exists_inv.mpr ⟨z i,Ring.inverse_mul_cancel _ (hu i)⟩
    · exact hu i
  · convert hw using 1
    funext i
    unfold reflect
    split
    · rw [Ring.inverse_pow,Ring.inverse_inverse ((hu i).pow N),add_comm]
    · rfl

theorem map_inverse (f : A →+* B) {a : A} (ha : IsUnit a) :
    f (Ring.inverse a) = Ring.inverse (f a) := by
  apply (ha.map f).mul_right_cancel
  rw [← map_mul,Ring.inverse_mul_cancel _ ha,map_one,Ring.inverse_mul_cancel _ (ha.map f)]

def inversion (p : R[X]) (hn : 0 < N) (b : Fin s → Bool) : Motion (Pair p s N) where
  move _ := reflect b
  valid := pair_reflect hn b
  natural := by
    intro B C _ _ φ ψ z h
    have hu := ((pair_ring hn).mp h).1
    funext i
    unfold reflect
    simp only [Function.comp_apply]
    split
    · exact map_inverse ψ (hu i)
    · rfl

theorem inversion_aut (hn : 0 < N) (b : Fin s → Bool) (hx : Models (Pair p s N) x) :
    ∃ e : A ≃ₐ[R] A, ∀ i, e (x i) = reflect b x i := by
  have hi : (inversion p hn b).Inverts (inversion p hn b) := by
    intro B _ φ z h
    have hu := ((pair_ring hn).mp h).1
    funext i
    simp only [inversion,reflect]
    split
    · exact Ring.inverse_inverse (hu i)
    · rfl
  obtain ⟨e,he⟩ := hx.substitution hi hi
  exact ⟨e,congrFun (he A (algebraMap R A) ⟨RingHom.id A,rfl⟩)⟩

end RPH.Ordered.Family
