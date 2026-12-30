module

public import RPH.JointModel
public import RPH.Examples

@[expose] public section


/-! The geometric-series polynomial before rounding. -/
noncomputable section
open Polynomial RPH.Groups
namespace RPH.Radical

def geometric (d : ℕ) (q : ℚ) : ℚ[X] :=
  monicFamily fun i : Fin d => q^(i.val+1)

variable {q : ℚ} {d : ℕ}

theorem geometric_sum (d : ℕ) (q : ℚ) :
    geometric d q = ∑ i ∈ Finset.range (d+1), C q ^ i * X^(d-i) := by
  rw [Finset.sum_range_succ',← Fin.sum_univ_eq_sum_range]
  simp [geometric,monicFamily,add_comm]

theorem geometric_mul (d : ℕ) (q : ℚ) :
    geometric d q * (C q - X) = C q ^ (d+1) - X^(d+1) := by
  rw [geometric_sum]
  exact geom_sum₂_mul _ _ (d+1)

theorem geometric_ne_zero (d : ℕ) (q : ℚ) : geometric d q ≠ 0 := by
  cases d with
  | zero => simp [geometric,monicFamily]
  | succ d => exact (Joint.shape (Nat.succ_pos d) _).1.ne_zero

theorem geometric_five (q : ℚ) :
    geometric 5 q = (X + C q)*(X^2 + C q*X + (C q)^2)*(X^2 - C q*X + (C q)^2) := by
  rw [← Examples.geometric_factorization]
  norm_num [geometric,monicFamily,Fin.sum_univ_succ]
  ring

theorem relative_error (j m : ℕ) :
    |(⌊((3:ℝ)/2)^(j*m)⌋:ℝ) - ((3:ℝ)/2)^(j*m)| / ((3:ℝ)/2)^(j*m) <
      ((2:ℝ)/3)^(j*m) := by
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _)),
    div_lt_iff₀ (by positivity),← mul_pow]
  norm_num
  exact Int.fract_lt_one _

variable {L : Type} [Field L] [Algebra ℚ L]

theorem geometric_nonroot (hq : q ≠ 0) (d : ℕ) :
    aeval (algebraMap ℚ L q) (geometric d q) ≠ 0 := by
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  rw [geometric_sum,map_sum]
  have e (i : ℕ) (hi : i ∈ Finset.range (d+1)) :
      aeval (algebraMap ℚ L q) (C q ^ i * X^(d-i)) = (algebraMap ℚ L q)^d := by
    rw [map_mul,map_pow,map_pow,aeval_C,aeval_X,← pow_add,
      Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  rw [Finset.sum_congr rfl e,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d))
    (pow_ne_zero _ ((map_ne_zero_iff _ (algebraMap ℚ L).injective).mpr hq))

theorem geometric_root_iff (hq : q ≠ 0) (z : L) :
    z ∈ (geometric d q).rootSet L ↔
      ∃ ξ : L, ξ^(d+1) = 1 ∧ ξ ≠ 1 ∧ z = algebraMap ℚ L q * ξ := by
  have hn : algebraMap ℚ L q ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ L).injective).mpr hq
  have h := congrArg (aeval z) (geometric_mul d q)
  rw [map_mul,map_sub,map_sub,map_pow,map_pow,aeval_C,aeval_X] at h
  rw [mem_rootSet,and_iff_right (geometric_ne_zero _ _)]
  constructor
  · intro he
    have hz : z ≠ algebraMap ℚ L q := by
      rintro rfl
      exact geometric_nonroot hq d he
    rw [he,zero_mul] at h
    refine ⟨z / algebraMap ℚ L q,?_,mt (div_eq_one_iff_eq hn).mp hz,
      (mul_div_cancel₀ _ hn).symm⟩
    rw [div_pow,← (sub_eq_zero.mp h.symm),div_self (pow_ne_zero _ hn)]
  · rintro ⟨ξ,hξ,hi,rfl⟩
    have he : algebraMap ℚ L q - algebraMap ℚ L q * ξ ≠ 0 := by
      simpa using sub_ne_zero.mpr (show algebraMap ℚ L q ≠ algebraMap ℚ L q * ξ by
        intro he
        exact hi (mul_left_cancel₀ hn (he.symm.trans (mul_one _).symm)))
    rw [mul_pow,hξ,mul_one,sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right he

end RPH.Radical
