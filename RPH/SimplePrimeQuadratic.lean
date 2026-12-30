module

public import RPH.EdgeQuadratic
public import RPH.RealThreshold

@[expose] public section


/-! A quadratic nonunit with a positive contracting conjugate. -/
noncomputable section
open Polynomial RPH.Edge
open scoped Classical
namespace RPH.SimplePrime.Quadratic

def alpha : ℝ := 2 + Real.sqrt 2
def beta : ℝ := 2 - Real.sqrt 2
def value (m : ℕ) : ℤ := ⌊alpha^m⌋ + 1

theorem bounds : 1 < alpha ∧ 0 < beta ∧ beta < 1 := by
  unfold alpha beta
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hp := Real.sqrt_nonneg 2
  constructor
  · linarith
  constructor <;> nlinarith

theorem equations : alpha^2 - 4*alpha + 2 = 0 ∧ beta^2 - 4*beta + 2 = 0 := by
  unfold alpha beta
  constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem data :
    IsIntegral ℤ alpha ∧ minpoly ℚ alpha = quadratic ℚ 4 2 ∧
      (minpoly ℚ alpha).natDegree = 2 := by
  have hi : Irrational alpha := by
    simpa [alpha] using irrational_sqrt_two.natCast_add 2
  obtain ⟨h,h',hd,_⟩ := quadratic_data 4 2 hi (by push_cast; exact equations.1)
  exact ⟨h,h',hd⟩

theorem nonunit : ¬ IsIntegral ℤ alpha⁻¹ := by
  intro hi
  have he : alpha⁻¹ + alpha⁻¹ - (alpha⁻¹)^2 = (1:ℝ)/2 := by
    have hp := zero_lt_one.trans bounds.1
    field_simp
    linarith [equations.1]
  apply rational_gap (1/2) 0 (by norm_num) (by norm_num)
  have hh := (hi.add hi).sub (hi.pow 2)
  rw [he] at hh
  simpa using hh

theorem pisot : Main.Pisot alpha := by
  refine ⟨bounds.1,data.1,fun z hz hn => ?_⟩
  have h := aeval_eq_zero_of_mem_rootSet hz
  rw [data.2.1] at h
  norm_num [quadratic] at h
  have e : (z-(alpha : ℂ))*(z-(beta : ℂ)) = 0 := by
    have hs : ((Real.sqrt 2 : ℝ) : ℂ)^2 = 2 := by
      rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
      norm_num
    unfold alpha beta
    push_cast
    linear_combination h - hs
  have he := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hn))
  rw [he,Complex.norm_real,Real.norm_of_nonneg bounds.2.1.le]
  exact bounds.2.2

theorem rank : Main.threshold_rank alpha = 2 := by
  have hn : ¬ Main.Salem alpha := by
    rintro ⟨_,_,_,z,hz,he⟩
    have ne : z ≠ alpha := by
      rintro rfl
      rw [Complex.norm_real,Real.norm_of_nonneg (zero_lt_one.trans bounds.1).le] at he
      exact bounds.1.ne' he
    exact (pisot.2.2 z hz ne).ne he
  simp [Main.threshold_rank,hn,nonunit,data.2.2]

theorem below : Main.below alpha 1 := by
  intro n hn
  have he := hn.2 (show 0 < 1 ∧ (Main.Pisot (alpha^1) ∨ Main.Salem (alpha^1)) by
    rw [pow_one]; exact ⟨by decide,Or.inl pisot⟩)
  have hp : 0 < n := hn.1.1
  rw [show n = 1 by omega,pow_one,rank]
  decide

def recurrence : ℕ → ℤ
  | 0 => 2
  | 1 => 4
  | n+2 => 4 * recurrence (n+1) - 2 * recurrence n

theorem trace_eq (n : ℕ) : (recurrence n : ℝ) = alpha^n + beta^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [recurrence]
  | one => norm_num [recurrence,alpha,beta]
  | more n a b =>
    rw [recurrence]
    push_cast
    rw [a,b,pow_add alpha n 2,pow_add beta n 2,pow_succ alpha n,pow_succ beta n]
    linear_combination -(alpha^n)*equations.1 - (beta^n)*equations.2

theorem value_eq (m : ℕ) : value m = recurrence m := by
  by_cases hm : m = 0
  · simp [hm,value,recurrence]
  have h := trace_eq m
  have hu := pow_lt_one₀ bounds.2.1.le bounds.2.2 hm
  have hp := pow_pos bounds.2.1 m
  rw [value,← eq_sub_iff_add_eq,Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

theorem value_positive (m : ℕ) : 0 < value m := by
  have hp := zero_lt_one.trans bounds.1
  unfold value
  have hf := Int.floor_nonneg.mpr (show 0 ≤ alpha^m by positivity)
  omega

theorem divisible (m : ℕ) : (2:ℤ) ^ (m/2) ∣ value m := by
  rw [value_eq]
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => norm_num
  | more n a b =>
    have h : (2:ℤ)^(n/2) ∣ recurrence (n+1) :=
      (pow_dvd_pow 2 (by omega : n/2 ≤ (n+1)/2)).trans b
    rw [show (n+2)/2 = n/2 + 1 by omega,pow_succ',recurrence]
    exact dvd_sub (mul_dvd_mul (by norm_num : (2:ℤ) ∣ 4) h) (mul_dvd_mul_left _ a)

end RPH.SimplePrime.Quadratic
