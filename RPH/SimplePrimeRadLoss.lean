module

public import RPH.SimplePrimeRad
public import Mathlib.Tactic.Linarith

@[expose] public section


/-! The full loss at repeated primes outside a fixed finite set and
the bounded contribution of the excluded primes to squarefree divisors. -/
noncomputable section
open Finset
namespace RPH.SimplePrime

def repeated (T : Finset ℕ) (b : ℤ) : ℝ :=
  ∑ p ∈ b.natAbs.primeFactors \ T with 2 ≤ b.natAbs.factorization p,
    (b.natAbs.factorization p : ℝ) * Real.log p

theorem lograd_eq (b : ℤ) : lograd b = ∑ p ∈ b.natAbs.primeFactors, Real.log p := by
  rw [lograd,rad,Nat.cast_prod,Real.log_prod]
  exact fun p hp => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero

theorem logR1_eq (b : ℤ) : logR1 b =
    ∑ p ∈ b.natAbs.primeFactors with b.natAbs.factorization p = 1, Real.log p := by
  rw [logR1,R1,Nat.cast_prod,Real.log_prod]
  exact fun p hp => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).ne_zero

theorem logsf_eq (b : ℤ) : logsf b =
    ∑ p ∈ b.natAbs.primeFactors with Odd (b.natAbs.factorization p), Real.log p := by
  rw [logsf,sf,Nat.cast_prod,Real.log_prod]
  exact fun p hp => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).ne_zero

theorem logR1_le_logsf (b : ℤ) : logR1 b ≤ logsf b := by
  rw [logR1_eq,logsf_eq]
  apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => Real.log_natCast_nonneg p)
  intro p hp
  obtain ⟨h,h'⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨h,h'.symm ▸ odd_one⟩

theorem logsf_le_lograd (b : ℤ) : logsf b ≤ lograd b := by
  rw [logsf_eq,lograd_eq]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => Real.log_natCast_nonneg p)

theorem repeated_nonneg (T : Finset ℕ) (b : ℤ) : 0 ≤ repeated T b :=
  sum_nonneg fun p _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)

theorem simple_remainder (T : Finset ℕ) (b : ℤ) :
    untruncated T b - repeated T b ≤ logR1 b := by
  rw [untruncated,repeated,logR1_eq,sum_filter (fun p => 2 ≤ _),← sum_sub_distrib]
  refine le_trans (b := ∑ p ∈ b.natAbs.primeFactors \ T with
    b.natAbs.factorization p = 1, Real.log p) ?_ ?_
  · rw [sum_filter]
    apply sum_le_sum
    intro p hp
    have he : b.natAbs.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (mem_sdiff.mp hp).1
    by_cases hn : 2 ≤ b.natAbs.factorization p
    · simp only [ite_eq_left hn,sub_self,ite_eq_right (show b.natAbs.factorization p ≠ 1 by omega),
        le_refl]
    · have hone : b.natAbs.factorization p = 1 := by omega
      simp [hone]
  · exact sum_le_sum_of_subset_of_nonneg
      (filter_subset_filter _ sdiff_subset) (fun p _ _ => Real.log_natCast_nonneg p)

theorem repeated_bound (T : Finset ℕ) (b : ℤ) :
    repeated T b ≤ 2 * (untruncated T b - lograd b + ∑ p ∈ T, Real.log p) := by
  let C := ∑ p ∈ T, Real.log p
  let D := ∑ p ∈ b.natAbs.primeFactors \ T, Real.log p
  have hrad : lograd b ≤ C + D := by
    rw [lograd_eq,← sum_inter_add_sum_sdiff _ T]
    exact add_le_add_left (sum_le_sum_of_subset_of_nonneg inter_subset_right
      (fun p _ _ => Real.log_natCast_nonneg p)) _
  apply le_trans (b := 2 * (untruncated T b - D)) _ (by unfold C at hrad; linarith)
  unfold repeated untruncated D
  rw [sum_filter,← sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro p hp
  have he : b.natAbs.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (mem_sdiff.mp hp).1
  by_cases hn : 2 ≤ b.natAbs.factorization p
  · rw [ite_eq_left hn]
    have h' : (2 : ℝ) ≤ ↑(b.natAbs.factorization p) := by exact_mod_cast hn
    linarith [mul_le_mul_of_nonneg_right h' (Real.log_natCast_nonneg p)]
  · have hone : b.natAbs.factorization p = 1 := by omega
    simp [hone]

theorem lograd_bound (T : Finset ℕ) (b : ℤ) :
    lograd b ≤ untruncated T b + ∑ p ∈ T, Real.log p := by
  linarith [repeated_bound T b,repeated_nonneg T b]

theorem untruncated_empty (b : ℤ) (hb : b ≠ 0) :
    untruncated ∅ b = Real.log |(b : ℝ)| := by
  have hn : ∀ p ∈ b.natAbs.primeFactors, (p : ℝ) ^ b.natAbs.factorization p ≠ 0 :=
    fun _ hp => pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have he : |(b : ℝ)| = (b.natAbs : ℝ) := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [untruncated,sdiff_empty,he]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization (Int.natAbs_ne_zero.mpr hb),Nat.cast_prod]
  simp only [Nat.cast_pow,Real.log_prod hn,Real.log_pow]

end RPH.SimplePrime
