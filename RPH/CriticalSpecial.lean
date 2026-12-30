module

public import RPH.CriticalForms
public import RPH.CriticalValues

@[expose] public section


/-! The two binomial witnesses and the formulas for their critical values. -/
noncomputable section
open Polynomial
namespace RPH.Critical

variable {K : Type} [Field K] [CharZero K] {d : ℕ} {a c x : K}

theorem cast_pos (hd : 2 ≤ d) : (d:K) ≠ 0 ∧ (d:K)-1 ≠ 0 := by
  exact ⟨Nat.cast_ne_zero.mpr (by omega),sub_ne_zero.mpr (by exact_mod_cast (show d ≠ 1 by omega))⟩

theorem binomial_simple (hd : 0 < d) (ha : a ≠ 0) (hc : c ≠ 0) :
    (C a * X^d - C c).Separable := by
  rw [show C a * X^d - C c = C a * (X^d - C (c/a)) by
    rw [mul_sub,← map_mul,mul_div_cancel₀ _ ha]]
  exact Separable.unit_mul (isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha))
    (separable_X_pow_sub_C _ (Nat.cast_ne_zero.mpr hd.ne') (div_ne_zero hc ha))

def trin (d : ℕ) (a : K) : K[X] := X^d - C a * X

def single (d : ℕ) (a : K) (i : Fin (d-1)) : K := if i.val+2 = d then -a else 0

omit [CharZero K] in
theorem single_form (hd : 2 ≤ d) (a : K) : form d (single d a) = trin d a := by
  let j : Fin (d-1) := ⟨d-2,by omega⟩
  have hj : j.val + 2 = d := by dsimp [j]; omega
  rw [form,tail,Finset.sum_eq_single j,trin,single,ite_eq_left hj,show d-(j.val+1) = 1 by omega]
  · simp [sub_eq_add_neg]
  · intro i _ h
    have hn : i.val+2 ≠ d := fun he => h (Fin.ext (by omega))
    simp [single,hn]
  · simp

omit [CharZero K] in
theorem trin_deriv (d : ℕ) (a : K) : (trin d a).derivative = C (d:K) * X^(d-1) - C a := by
  simp [trin,derivative_X_pow]

theorem trin_simple (hd : 2 ≤ d) (ha : a ≠ 0) : (trin d a).derivative.Separable := by
  rw [trin_deriv]
  exact binomial_simple (by omega) (cast_pos hd).1 ha

omit [CharZero K] in
theorem trin_critical (d : ℕ) (a x : K) :
    (trin d a).derivative.eval x = 0 ↔ (d:K) * x^(d-1) = a := by
  rw [trin_deriv,eval_sub,eval_mul,eval_C,eval_C,eval_pow,eval_X,sub_eq_zero]

theorem trin_value (hd : 2 ≤ d) (hx : (trin d a).derivative.eval x = 0) :
    (trin d a).eval x = (a / (d:K) - a) * x := by
  have he := (trin_critical d a x).mp hx
  have hx' : x^(d-1) = a / (d:K) := (eq_div_iff (cast_pos hd).1).mpr (by rwa [mul_comm])
  rw [trin,eval_sub,eval_mul,eval_C,eval_X,eval_pow,eval_X,← hx',sub_mul,← pow_succ,
    Nat.sub_add_cancel (by omega : 1 ≤ d)]

theorem trin_nonzero (hd : 2 ≤ d) (ha : a ≠ 0) : a / (d:K) - a ≠ 0 := by
  intro h
  exact mul_ne_zero ha (cast_pos hd (K := K)).2
    (by linear_combination -((div_eq_iff (cast_pos hd).1).mp (sub_eq_zero.mp h)))

theorem trin_good (hd : 2 ≤ d) (ha : a ≠ 0) :
    Simple (trin d a).derivative (trin d a) ∧
    ∀ x, (trin d a).derivative.eval x = 0 → (trin d a).eval x ≠ 0 := by
  refine ⟨⟨trin_simple hd ha,?_⟩,fun x hx => ?_⟩
  · intro x hx y hy he
    dsimp only at he
    rw [trin_value hd hx,trin_value hd hy] at he
    exact mul_left_cancel₀ (trin_nonzero hd ha) he
  · rw [trin_value hd hx]
    refine mul_ne_zero (trin_nonzero hd ha) ?_
    rintro rfl
    apply ha
    rw [← (trin_critical _ _ _).mp hx,zero_pow (by omega),mul_zero]

omit [CharZero K] in
theorem prod_special (d : ℕ) (c : K) : prodForm d c 0 = X^d + C c := by
  simp [prodForm,tail]

omit [CharZero K] in
theorem prod_numer (hd : 2 ≤ d) (c : K) :
    numer (X^d + C c) = C ((d:K)-1) * X^d - C c := by
  rw [numer,derivative_add,derivative_C,add_zero,derivative_X_pow,mul_left_comm,
    ← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ d),map_sub,map_one]
  ring

theorem prod_critical (hd : 2 ≤ d) (c x : K) :
    (numer (X^d + C c)).eval x = 0 ↔ x^d = c / ((d:K)-1) := by
  rw [prod_numer hd,eval_sub,eval_mul,eval_C,eval_C,eval_pow,eval_X,sub_eq_zero,
    eq_div_iff (cast_pos hd).2,mul_comm]

omit [CharZero K] in
theorem prod_critical_value (d : ℕ) (c x : K) :
    (-(X^d + C c).derivative).eval x = -(d:K) * x^(d-1) := by
  simp [derivative_X_pow]

theorem prod_good (hd : 2 ≤ d) (hc : c ≠ 0) :
    Simple (numer (X^d + C c)) (-(X^d + C c).derivative) := by
  refine ⟨by rw [prod_numer hd]; exact binomial_simple (by omega) (cast_pos hd).2 hc,?_⟩
  intro x hx y hy h
  dsimp only at h
  rw [prod_critical_value,prod_critical_value] at h
  have he := mul_left_cancel₀ (neg_ne_zero.mpr (cast_pos hd (K := K)).1) h
  have h₁ := (prod_critical hd _ _).mp hx
  have h₂ := (prod_critical hd _ _).mp hy
  have hx' := h₁.trans h₂.symm
  have hz : x^(d-1) ≠ 0 := pow_ne_zero _ (fun e => div_ne_zero hc (cast_pos hd).2
    (h₁.symm.trans (by rw [e,zero_pow (by omega)])))
  apply mul_left_cancel₀ hz
  rw [← pow_succ,he,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)]
  exact hx'

end RPH.Critical
