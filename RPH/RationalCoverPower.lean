module

public import RPH.RationalCover

@[expose] public section


/-! Power substitution and the moving constant and linear coefficients. -/
noncomputable section
open Polynomial
namespace RPH.RationalCover

variable {p q f : ℂ[X]} {V : Finset ℂ} {d N : ℕ}

def AvoidZero (p q : ℂ[X]) (V : Finset ℂ) : Prop :=
  ∀ z : Total p q V, z.val ≠ 0

abbrev power (p : ℂ[X]) (N : ℕ) := p.comp (X ^ N)

theorem power_eval (p : ℂ[X]) (N : ℕ) (z : ℂ) : (power p N).eval z = p.eval (z ^ N) := by
  rw [power, eval_comp, eval_pow, eval_X]

theorem power_eq (p q : ℂ[X]) (N : ℕ) (t : ℂ) :
    power p N - C t * power q N = power (p - C t * q) N := by
  rw [power, power, power, sub_comp, mul_comp, C_comp]

theorem regular_of_degree (hd : 0 < d)
    (he : ∀ t : Base V, (p - C (t : ℂ) * q).natDegree = d)
    (hs : ∀ (t : Base V) (z : ℂ), (p - C (t : ℂ) * q).eval z = 0 →
      (p - C (t : ℂ) * q).derivative.eval z ≠ 0)
    (hq : ∀ (t : Base V) (z : ℂ), (p - C (t : ℂ) * q).eval z = 0 → q.eval z ≠ 0) :
    Regular p q V d :=
  ⟨fun t hh => hd.ne (by rw [← he t, hh, natDegree_zero]), he, hs, hq⟩

theorem Regular.pow (h : Regular p q V d) (hd : 0 < d) (hz : AvoidZero p q V)
    (hN : 0 < N) : Regular (power p N) (power q N) V (d * N) := by
  refine regular_of_degree (Nat.mul_pos hd hN) ?_ ?_ ?_
  · intro t
    rw [power_eq, power, natDegree_comp, h.degree, natDegree_X_pow]
  · intro t z he
    rw [power_eq, power_eval] at he
    have hq := h.den t _ he
    have hne : z ^ N ≠ 0 := hz (mkFiber t _ hq ((eval_zero_iff hq).mp he)).val
    have h0 : z ≠ 0 := by rintro rfl; exact hne (zero_pow hN.ne')
    rw [power_eq, power, derivative_comp, derivative_X_pow, eval_mul, eval_mul, eval_C,
      eval_pow, eval_X, eval_comp, eval_pow, eval_X]
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hN.ne') (pow_ne_zero _ h0))
      (h.simple t _ he)
  · intro t z he
    rw [power_eq, power_eval] at he
    rw [power_eval]
    exact h.den t _ he

theorem polynomial (hd : 0 < d) (hf : f.natDegree = d)
    (hc : ∀ x, f.derivative.eval x = 0 → f.eval x ∈ V) :
    Regular f 1 V d := by
  refine regular_of_degree hd (fun t => by rw [mul_one, natDegree_sub_C, hf]) ?_
    (fun _ _ _ => by rw [eval_one]; exact one_ne_zero)
  intro t z he
  rw [mul_one, eval_sub, eval_C, sub_eq_zero] at he
  rw [mul_one, map_sub, derivative_C, sub_zero]
  exact fun e => t.property (he ▸ hc z e)

theorem polynomial_avoid (h0 : f.eval 0 ∈ V) : AvoidZero f 1 V := by
  intro z hz
  apply z.property.2
  rw [hz, eval_one, div_one]
  exact h0

theorem pole_avoid : AvoidZero p X V := by
  intro z
  simpa only [eval_X] using z.property.1

theorem fixedProduct (hd : 2 ≤ d) (hf : f.natDegree = d) (h0 : f.eval 0 ≠ 0)
    (hc : ∀ x, (X * f.derivative - f).eval x = 0 → (-f.derivative).eval x ∈ V) :
    Regular (-f) X V d := by
  refine regular_of_degree (by omega) ?_ ?_ ?_
  · intro t
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_neg, hf]
    rw [natDegree_neg, hf]
    exact (natDegree_C_mul_le _ _).trans_lt (by rw [natDegree_X]; omega)
  · intro t z he hs
    rw [map_sub, map_neg, derivative_C_mul, derivative_X, mul_one,
      eval_sub, eval_C, sub_eq_zero] at hs
    have h := hc z (by
      rw [eval_sub, eval_mul, eval_X]
      rw [eval_sub, eval_neg, eval_mul, eval_C, eval_X, ← hs, eval_neg] at he
      linear_combination he)
    exact t.property (hs ▸ h)
  · intro t z he hz
    rw [eval_X] at hz
    subst z
    rw [eval_sub, eval_neg, eval_mul, eval_X, mul_zero, sub_zero] at he
    exact h0 (neg_eq_zero.mp he)

end RPH.RationalCover
