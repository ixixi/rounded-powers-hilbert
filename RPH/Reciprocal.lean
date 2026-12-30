module

public import RPH.Newton
public import Mathlib.RingTheory.Polynomial.Chebyshev

@[expose] public section


/-! The corresponding change of coordinates for reciprocal pairs. -/
noncomputable section
open scoped Classical
open Polynomial Finset
namespace RPH.Reciprocal
open Newton

variable {s d : ℕ} {ι : Type} {K : Type} [Field K] [Algebra ℂ K]

def T (j : ℕ) : ℂ[X] := Chebyshev.C ℂ j

theorem recurrence (j : ℕ) : T (j+2) = X * T (j+1) - T j := by
  simp [T]

theorem bounds (j : ℕ) :
    (T j).natDegree ≤ j ∧ (0 < j → (T j - X^j).natDegree < j) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [T,Chebyshev.C_zero]
  | one => simp [T,Chebyshev.C_one]
  | more n ih₀ ih₁ =>
    rw [recurrence]
    constructor
    · apply (natDegree_sub_le _ _).trans
      apply max_le
      · apply natDegree_mul_le.trans
        rw [natDegree_X]
        omega
      · exact le_trans ih₀.1 (by omega)
    · intro _
      rw [show X * T (n+1) - T n - X^(n+2) = X * (T (n+1) - X^(n+1)) - T n by ring]
      apply lt_of_le_of_lt (natDegree_sub_le _ _)
      rw [max_lt_iff]
      refine ⟨lt_of_le_of_lt natDegree_mul_le ?_,by omega⟩
      rw [natDegree_X]
      have h := ih₁.2 (Nat.succ_pos n)
      omega

theorem chebyshev (x : K) (hx : x ≠ 0) (n : ℕ) :
    aeval (x+x⁻¹) (T n) = x^n+(x⁻¹)^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [T,Chebyshev.C_zero,show (2 : ℂ[X]) = 1+1 by norm_num]
  | one => simp [T,Chebyshev.C_one]
  | more n ih₀ ih₁ =>
    rw [recurrence,map_sub,map_mul,aeval_X,ih₁,ih₀]
    simp only [pow_succ]
    field_simp
    ring

variable [Fintype ι]

def sides (v : ι → K) (i : ι) := v i + (v i)⁻¹

def pair (v : ι → K) (j : ℕ) := ∑ i, (v i^j+((v i)⁻¹)^j)

theorem difference (v : ι → K) (hv : ∀ i, v i ≠ 0) (n : ℕ) (hn : 0 < n) :
    pair v n - P (sides v) n =
      ∑ j ∈ range n, (T n - X^n).coeff j • P (sides v) j := by
  rw [pair,P,← sum_sub_distrib]
  simp_rw [P,Finset.smul_sum]
  rw [Finset.sum_comm (s := range n)]
  refine sum_congr rfl (fun i _ => ?_)
  rw [← aeval_eq_sum_range' ((bounds n).2 hn),map_sub,map_pow,aeval_X,sides,chebyshev _ (hv i)]

theorem simultaneous (v : ι → K) (hv : ∀ i, v i ≠ 0) (S : Subalgebra ℂ K)
    (h : ∀ j : ℕ, 0 < j → j ≤ d → pair v j ∈ S ∨ P (sides v) j ∈ S) (j : ℕ)
    (h₀ : 0 < j) (hj : j ≤ d) : pair v j ∈ S ∧ P (sides v) j ∈ S := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hh : pair v j - P (sides v) j ∈ S := by
      rw [difference v hv j h₀]
      refine S.sum_mem (fun i hi => S.smul_mem ?_ _)
      rw [mem_range] at hi
      by_cases h' : i = 0
      · simp [P,h']
      · exact (ih i hi (Nat.pos_of_ne_zero h') (by omega)).2
    rcases h j h₀ hj with hp|he
    · exact ⟨hp,by simpa using S.sub_mem hp hh⟩
    · exact ⟨by simpa using S.add_mem hh he,he⟩

theorem same_algebra (v : ι → K) (hv : ∀ i, v i ≠ 0) (d : ℕ) :
    Algebra.adjoin ℂ (Set.range (first d (pair v))) =
    Algebra.adjoin ℂ (Set.range (first d (P (sides v)))) := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact (simultaneous v hv _ (fun _ h₀ hj => .inr (first_mem h₀ hj))
      (i.val+1) (Nat.succ_pos _) i.isLt).1
  · apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact (simultaneous v hv _ (fun _ h₀ hj => .inl (first_mem h₀ hj))
      (i.val+1) (Nat.succ_pos _) i.isLt).2

theorem regular_iff (v : ι → Functions s ℂ) (hv : ∀ i, v i ≠ 0) (d : ℕ) :
    RegularMap (first d (pair v)) ↔ RegularMap (first d (E (sides v))) := by
  have h := (same_algebra v hv d).trans (Newton.same_algebra (sides v) d)
  exact ⟨transfer h, transfer h.symm⟩

end RPH.Reciprocal
