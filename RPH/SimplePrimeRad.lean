module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section


/-! Three distinct squarefree divisors of a nonzero integer. The empty
products are one. The auxiliary definitions at zero will not be used. -/
noncomputable section
open Finset
namespace RPH.SimplePrime

def rad (b : ℤ) : ℕ := ∏ p ∈ b.natAbs.primeFactors, p

def R1 (b : ℤ) : ℕ :=
  ∏ p ∈ b.natAbs.primeFactors with b.natAbs.factorization p = 1, p

def sf (b : ℤ) : ℕ :=
  ∏ p ∈ b.natAbs.primeFactors with Odd (b.natAbs.factorization p), p

def lograd (b : ℤ) : ℝ := Real.log (rad b)
def logR1 (b : ℤ) : ℝ := Real.log (R1 b)
def logsf (b : ℤ) : ℝ := Real.log (sf b)

/-- The untruncated sum outside the fixed set of rational primes. -/
def untruncated (T : Finset ℕ) (b : ℤ) : ℝ :=
  ∑ p ∈ b.natAbs.primeFactors \ T, (b.natAbs.factorization p : ℝ) * Real.log p

theorem rad_pos (b : ℤ) : 0 < rad b :=
  prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem R1_pos (b : ℤ) : 0 < R1 b :=
  prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos

theorem sf_pos (b : ℤ) : 0 < sf b :=
  prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos

end RPH.SimplePrime
