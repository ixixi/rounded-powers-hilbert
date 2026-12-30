module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section


/-! Exact floor identities used in the elementary examples. -/
namespace RPH.Examples

/-- The trace of every nonnegative power is an integer, by the quadratic
recurrence with integral trace and norm. -/
theorem integral_trace (x y : ℝ) (p q : ℤ) (hp : x + y = p) (hq : x * y = q)
    (n : ℕ) : ∃ a : ℤ, x ^ n + y ^ n = a := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨2,by norm_num⟩
  | one => exact ⟨p,by simpa⟩
  | more n hn hn1 =>
    obtain ⟨a,ha⟩ := hn
    obtain ⟨b,hb⟩ := hn1
    refine ⟨p*b-q*a,?_⟩
    push_cast
    rw [← ha, ← hb, ← hp, ← hq]
    ring

theorem even_trace_floor (x y : ℝ) (p q : ℤ) (hp : x + y = p) (hq : x * y = q)
    (hy : -1 < y) (hy' : y < 0) (n : ℕ) (hn : 0 < n) :
    (⌊x ^ (2*n)⌋ : ℝ) + 1 = x ^ (2*n) + y ^ (2*n) := by
  obtain ⟨a,ha⟩ := integral_trace x y p q hp hq (2*n)
  have hpos : 0 < y ^ (2*n) := by
    rw [pow_mul]
    exact pow_pos (sq_pos_of_ne_zero hy'.ne) _
  have hlt : y ^ (2*n) < 1 := by
    rw [pow_mul]
    exact pow_lt_one₀ (sq_nonneg _) (by nlinarith) hn.ne'
  have hf : ⌊x ^ (2*n)⌋ = a - 1 := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  rw [hf,ha]
  push_cast
  ring

/-- At every positive even time the same two-coordinate obstruction applies. -/
theorem sqrt_three_obstruction (n : ℕ) (hn : 0 < n) :
    (⌊(1 + Real.sqrt 3) ^ (2*n)⌋ + 1) ^ 2 -
      (⌊(1 + Real.sqrt 3) ^ (2*(2*n))⌋ + 1) = 2 * ((2:ℤ) ^ n) ^ 2 := by
  let x := 1 + Real.sqrt 3
  let y := 1 - Real.sqrt 3
  have hp : x + y = (2:ℤ) := by unfold x y; push_cast; ring
  have h3 := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hq : x * y = (-2:ℤ) := by unfold x y; push_cast; nlinarith
  have hy : -1 < y := by unfold y; nlinarith
  have hy' : y < 0 := by unfold y; nlinarith [Real.sqrt_nonneg 3]
  have floor := even_trace_floor x y 2 (-2) hp hq hy hy'
  have prod : x ^ (2*n) * y ^ (2*n) = ((2:ℝ) ^ n) ^ 2 := by
    rw [← mul_pow, hq, pow_mul]
    push_cast
    rw [show (-2:ℝ)^2 = 2^2 by norm_num, ← pow_mul, ← pow_mul, mul_comm 2 n]
  apply (Int.cast_injective (α := ℝ))
  push_cast
  change ((⌊x ^ (2*n)⌋ : ℝ) + 1) ^ 2 - ((⌊x ^ (2*(2*n))⌋ : ℝ) + 1) = _
  rw [floor n hn, floor (2*n) (by omega)]
  have ex : x ^ (2*(2*n)) = (x ^ (2*n)) ^ 2 := by ring
  have ey : y ^ (2*(2*n)) = (y ^ (2*n)) ^ 2 := by ring
  rw [ex,ey]
  rw [← prod]
  ring

/-- A single-coordinate obstruction for the golden ratio. -/
theorem golden_obstruction (n : ℕ) (hn : 0 < n) :
    ∃ a : ℤ, ⌊((1 + Real.sqrt 5)/2) ^ (4*n)⌋ + 3 = a ^ 2 := by
  let x := (1 + Real.sqrt 5)/2
  let y := (1 - Real.sqrt 5)/2
  have hp : x + y = (1:ℤ) := by unfold x y; push_cast; ring
  have h5 := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hq : x * y = (-1:ℤ) := by unfold x y; push_cast; nlinarith
  have hy : -1 < y := by unfold y; nlinarith
  have hy' : y < 0 := by unfold y; nlinarith [Real.sqrt_nonneg 5]
  have floor := even_trace_floor x y 1 (-1) hp hq hy hy' (2*n) (by omega)
  obtain ⟨a,ha⟩ := integral_trace x y 1 (-1) hp hq (2*n)
  have prod : x ^ (2*n) * y ^ (2*n) = 1 := by
    rw [← mul_pow, hq, pow_mul]
    norm_num
  refine ⟨a,Int.cast_injective (α := ℝ) ?_⟩
  push_cast
  rw [show 4*n = 2*(2*n) by omega, ← ha]
  change (⌊x ^ (2*(2*n))⌋ : ℝ) + 3 = _
  rw [← mul_assoc 2 2 n] at floor ⊢
  have ex : x ^ (2*2*n) = (x ^ (2*n)) ^ 2 := by ring
  have ey : y ^ (2*2*n) = (y ^ (2*n)) ^ 2 := by ring
  rw [ex,ey] at floor
  rw [ex]
  nlinarith

theorem geometric_factorization {K : Type*} [CommRing K] (x q : K) :
    x^5 + q*x^4 + q^2*x^3 + q^3*x^2 + q^4*x + q^5 =
      (x + q)*(x^2 + q*x + q^2)*(x^2 - q*x + q^2) := by ring

theorem split_factorization {K : Type*} [CommRing K] (x q : K) :
    (x-q)*(x-2*q)*(x-3*q)*(x-4*q)*(x-5*q) =
      x^5 - 15*q*x^4 + 85*q^2*x^3 - 225*q^3*x^2 + 274*q^4*x - 120*q^5 := by ring

theorem quintic_first :
    let q := (3:ℝ)/2
    (⌊q⌋,⌊q^2⌋,⌊q^3⌋,⌊q^4⌋,⌊q^5⌋) = ((1:ℤ),2,3,5,7) ∧
    (⌊-15*q⌋,⌊85*q^2⌋,⌊-225*q^3⌋,⌊274*q^4⌋,⌊-120*q^5⌋) =
      ((-23:ℤ),191,-760,1387,-912) := by
  norm_num [Int.floor_eq_iff]

theorem gap_twenty_three :
    let q := (3:ℝ)/2
    ⌊q^23⌋ = 11222 ∧ ⌊q^46⌋ = 125949925 ∧
      ⌊q^46⌋ - ⌊q^23⌋ ^ 2 = (129:ℤ) ^ 2 := by
  norm_num [Int.floor_eq_iff]

theorem rational_part_example (t : ℝ) (ht : 1 ≤ t) :
    ⌊t + t⁻¹⌋ - ⌊t⌋ = 0 ∨ ⌊t + t⁻¹⌋ - ⌊t⌋ = 1 := by
  have h₁ := Int.floor_mono (show t ≤ t+t⁻¹ from
    le_add_of_nonneg_right (inv_nonneg.mpr (by linarith)))
  have h₂ := Int.floor_mono (show t+t⁻¹ ≤ t+1 from
    add_le_add_right (inv_le_one_of_one_le₀ ht) _)
  rw [Int.floor_add_one] at h₂
  omega

end RPH.Examples
