module

public import RPH.GapBinetBasic
public import RPH.RealThreshold

@[expose] public section


/-! Two fixed double covers for Fibonacci values and one for the
positive even progression of the quadratic nonunit. -/
noncomputable section
open Polynomial RPH.Applications RPH.Covers RPH.Edge
namespace RPH.GapBinet

/-- Both fixed covers, on the entire rational plane. -/
theorem fibonacci_covers :
    GeometricThin ℚ {z : Fin 2 → ℚ |
      IsSquare (MvPolynomial.eval z (5 * delta^2 + 4)) ∨
      IsSquare (MvPolynomial.eval z (5 * delta^2 - 4))} :=
  .union (double_cover fibonacci_nonsquares.1).2.2 (double_cover fibonacci_nonsquares.2).2.2

theorem fibonacci_value {x : ℝ} {m j : ℕ} (he : gap x m = (Nat.fib j : ℤ)) :
    IsSquare (MvPolynomial.eval (coords ℚ (floorSeq (consecutive x 2) m)) (5 * delta^2 + 4)) ∨
    IsSquare (MvPolynomial.eval (coords ℚ (floorSeq (consecutive x 2) m)) (5 * delta^2 - 4)) := by
  have hδ : MvPolynomial.eval (coords ℚ (floorSeq (consecutive x 2) m)) delta =
      (gap x m : ℚ) := delta_eval x m
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, hδ, he, Int.cast_natCast]
  obtain ⟨r,e|e⟩ := Nat.even_or_odd' j
  · left
    refine ⟨2 * (Nat.fib (j+1) : ℚ) - Nat.fib j, ?_⟩
    rw [← sq, lucas, e, pow_mul]
    norm_num
  · right
    refine ⟨2 * (Nat.fib (j+1) : ℚ) - Nat.fib j, ?_⟩
    rw [← sq, lucas, e, pow_succ (-1), pow_mul]
    norm_num
    ring

/-- Only fixed-cover avoidance is needed for the Fibonacci assertion. -/
theorem fibonacci_finite {x : ℝ} (hu : UH ℚ (floorSeq (consecutive x 2))) :
    {m : ℕ | ∃ j : ℕ, gap x m = (Nat.fib j : ℤ)}.Finite := by
  apply (hu _ fibonacci_covers).subset
  rintro m ⟨j,he⟩
  exact fibonacci_value he

/-- The trace expression with its original factor 1/2. -/
theorem trace_even (n : ℕ) (hn : 0 < n) :
    MvPolynomial.eval (coords ℚ (floorSeq (consecutive (1+Real.sqrt 3) 2) (2*n)))
      traceSquare = (2 : ℚ)^(2*n) := by
  have he := congrArg (Int.cast : ℤ → ℚ) (Examples.sqrt_three_obstruction n hn)
  push_cast at he
  simp [traceSquare,coords,floorSeq_consecutive]
  rw [he, ← pow_mul, mul_comm n 2]
  ring

/-- One fixed thin set over all rational points contains every floor
pair at a positive even time. -/
theorem trace_cover :
    GeometricThin ℚ {z : Fin 2 → ℚ | IsSquare (MvPolynomial.eval z traceSquare)} ∧
    ∀ m : ℕ, 0 < m → Even m →
      IsSquare (MvPolynomial.eval (coords ℚ (floorSeq (consecutive (1+Real.sqrt 3) 2) m))
        traceSquare) := by
  refine ⟨(double_cover trace_nonsquare).2.2, ?_⟩
  rintro _ hm ⟨n,rfl⟩
  rw [← two_mul, trace_even n (by omega), mul_comm 2 n, pow_mul]
  exact ⟨(2:ℚ)^n, sq _⟩

theorem trace_failure : ¬ UH ℚ (floorSeq (consecutive (1+Real.sqrt 3) 2)) := by
  intro h
  obtain ⟨B,hB⟩ := (h _ trace_cover.1).bddAbove
  have hmem := trace_cover.2 (2*(B+1)) (by omega) (even_two_mul _)
  have : 2*(B+1) ≤ B := hB hmem
  omega

open RPH.Series RPH.VojtaUse

/-- The threshold is expressed by the minimal polynomial of the real
base, with the same general inputs as the classification. -/
theorem fibonacci_below (hp : BranchPurity) (hc : Splitting.Comparison)
    (hs : OAI.NumberTheory.Vojta.Setup) (hv : Truncated) (hr : LogForm.RegularFactorial)
    {x : ℝ} (hx : 1 < x) (ha : IsAlgebraic ℚ x) (ht : Main.below x 2) :
    {m : ℕ | ∃ j : ℕ, gap x m = (Nat.fib j : ℤ)}.Finite :=
  fibonacci_finite ((Main.real_threshold hp hc hs hv hr hx ha (by decide : 0 < 2)
    _ (boundedRounding_floor _)).1.mp ht)

/-- At the nonunit boundary one coordinate succeeds and the explicit
quadratic cover obstructs two. -/
theorem quadratic_boundary (hp : BranchPurity) (hc : Splitting.Comparison)
    (hs : OAI.NumberTheory.Vojta.Setup) (hv : Truncated) (hr : LogForm.RegularFactorial) :
    Main.Positive (1+Real.sqrt 3) 1 ∧ ¬ UH ℚ (floorSeq (consecutive (1+Real.sqrt 3) 2)) :=
  ⟨Main.positive hp hc hs hv hr sqrt_three.two.1, trace_failure⟩

end RPH.GapBinet
