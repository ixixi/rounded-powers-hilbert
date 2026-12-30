module

public import RPH.CriticalOpen
public import RPH.CriticalSpecial

@[expose] public section


/-! Quantitative bounds on the critical values of w^d - a w as a tends to zero. -/
noncomputable section
open Polynomial Filter Topology
namespace RPH.Critical

variable {d : ℕ} {a x : ℂ}

theorem trin_bound (hd : 2 ≤ d) (ha : ‖a‖ < 1)
    (hx : (trin d a).derivative.eval x = 0) : ‖(trin d a).eval x‖ ≤ 2 * ‖a‖ := by
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have h := congrArg norm ((trin_critical d a x).mp hx)
  rw [norm_mul,Complex.norm_natCast,norm_pow] at h
  have he : ‖x‖ ≤ 1 := by
    by_contra! h'
    have hh : 1 ≤ ‖x‖^(d-1) := one_le_pow₀ h'.le
    nlinarith
  rw [trin_value hd hx,norm_mul,two_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) he).trans ((norm_sub_le _ _).trans
    (add_le_add_left ?_ _))
  rw [norm_div,Complex.norm_natCast]
  exact div_le_self (norm_nonneg _) (by linarith)

theorem trin_limit (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a : ℂ in 𝓝 0, ∀ x, (trin d a).derivative.eval x = 0 → ‖(trin d a).eval x‖ < ε := by
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) (show 0 < min 1 (ε/2) by positivity)]
    with a ha
  rw [Metric.mem_ball,dist_zero_right,lt_min_iff] at ha
  exact fun _ hx => (trin_bound hd ha.1 hx).trans_lt (by linarith [ha.2])

theorem marked_bound (hd : 2 ≤ d) (ha : ‖a‖ < 1) (hx : ‖x‖ = 2) :
    2 < ‖(trin d a).eval x‖ := by
  have hh : (4:ℝ) ≤ ‖x‖^d := by
    rw [hx]
    exact (by norm_num : (4:ℝ) ≤ 2^2).trans (pow_le_pow_right₀ (by norm_num) hd)
  have hl := norm_sub_norm_le (x^d) (a*x)
  rw [norm_mul,norm_pow] at hl
  rw [trin,eval_sub,eval_pow,eval_X,eval_mul,eval_C,eval_X]
  nlinarith

theorem marked_distinct (hd : 2 ≤ d) (hn : a ≠ 0) (ha : ‖a‖ < 1) :
    (trin d a).eval 2 ≠ (trin d a).eval (-2) := by
  have hl := marked_bound hd ha (x := 2) (by norm_num)
  simp only [trin,eval_sub,eval_mul,eval_pow,eval_X,eval_C] at hl ⊢
  intro h
  rcases Nat.even_or_odd d with h'|h'
  · rw [h'.neg_pow] at h
    exact hn (by linear_combination -h / 4)
  · rw [h'.neg_pow] at h
    have he : (2:ℂ)^d - a*2 = 0 := by linear_combination h/2
    rw [he,norm_zero] at hl
    norm_num at hl

theorem pair_witness (hd : 2 ≤ d) (hn : a ≠ 0) (ha : ‖a‖ < 1) :
    Pair (trin d a) := by
  have h (z : ℂ) (hz : ‖z‖ = 2) (x : ℂ) (hx : (trin d a).derivative.eval x = 0) :
      (trin d a).eval x ≠ (trin d a).eval z := by
    have ht := (trin_bound hd ha hx).trans_lt (show 2*‖a‖ < 2 by linarith)
    exact fun e => ((ht.trans (marked_bound hd ha hz)).ne (congrArg norm e))
  exact ⟨(trin_good hd hn).1,marked_distinct hd hn ha,h 2 (by norm_num),h (-2) (by norm_num)⟩

end RPH.Critical
