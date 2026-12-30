module

public import RPH.OrderedGeometricVieta

@[expose] public section


/-! A single equation for the complement of the simple, unmarked locus. -/
noncomputable section
open Polynomial
namespace RPH.Ordered.Geometric
variable {R D : Type} [CommRing R] [CommRing D] {p : R[X]} {s : ℕ}

def avoid (b : Bool) (p : R[X]) :=
  resultant p p.derivative p.natDegree (p.natDegree - 1) *
    if b then p.eval 2 * p.eval (-2) else p.eval 0

def Allowed (b : Bool) (p : R[X]) : Prop :=
  p.Separable ∧ if b then IsUnit (p.eval 2) ∧ IsUnit (p.eval (-2)) else IsUnit (p.eval 0)

theorem avoid_iff [Nontrivial D] [HasUniqueDiv D] (b : Bool) (hm : p.Monic) (i : R →+* D) :
    IsUnit (i (avoid b p)) ↔ Allowed b (p.map i) := by
  unfold avoid Allowed
  rw [map_mul,IsUnit.mul_iff,← resultant_map_map,← hm.natDegree_map i,
    ← derivative_map,← natDegree_derivative,isUnit_resultant_iff_isCoprime (hm.map i),separable_def]
  cases b
  · simp only [Bool.false_eq_true,ite_false,← eval_map_apply,map_zero]
  · simp only [ite_true,map_mul,IsUnit.mul_iff,← eval_map_apply,map_neg,map_ofNat]

theorem avoid_ne (b : Bool) (hm : p.Monic) (i : R →+* ℂ) (h : Allowed b (p.map i)) :
    avoid b p ≠ 0 :=
  fun h0 => ((avoid_iff b hm i).mpr h).ne_zero (by rw [h0,map_zero])

theorem is_unit_nat (i : Params s ℂ →+* D) {N : ℕ} (hn : 0 < N) : IsUnit (N : D) := by
  have h : IsUnit (N : ℂ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne')
  simpa only [map_natCast] using h.map (i.comp MvPolynomial.C)

end RPH.Ordered.Geometric
