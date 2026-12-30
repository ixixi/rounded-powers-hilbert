module

public import RPH.Applications
public import RPH.CoefficientBounds
public import Mathlib.Data.Nat.Squarefree

@[expose] public section


/-! Exact heights and the squarefree-part proof of the exponent bound. -/
noncomputable section
open Polynomial Filter Height
open scoped Classical
namespace RPH.Applications

theorem floor_identity (x : ℝ) (m : ℕ) :
    gap x m = ⌊2 * (⌊x^m⌋:ℝ) * Int.fract (x^m) + Int.fract (x^m)^2⌋ := by
  rw [gap, mul_comm 2 m, pow_mul, ← Int.floor_sub_intCast]
  congr 1
  rw [Int.fract,Int.cast_pow]
  ring

theorem gap_exact {n : ℕ} (hn : 0 < n) {s : ℤ} (hs : s ≠ 0) :
    polyHeight (gapFamily n s) = Real.log |(s:ℝ)| := by
  apply le_antisymm (gap_height hn hs)
  have lead : (gapFamily n s).coeff n = 1 := by
    rw [gapFamily,coeff_sub,coeff_X_pow,coeff_C,ite_eq_right hn.ne',ite_eq_left rfl,sub_zero]
  let d := Finsupp.single (1 : Fin 2) (1 : ℕ)
  have hd : d ≠ Finsupp.single 0 2 := fun e => by
    have := DFunLike.congr_fun e 1
    norm_num [d] at this
  have hc : ((gapFamily n s).coeff 0).coeff d = -(s:ℚ) := by
    simp only [gapFamily,coeff_sub,coeff_X_pow,ite_eq_right hn.ne,coeff_C_zero,zero_sub,
      MvPolynomial.coeff_neg,MvPolynomial.coeff_C_mul,delta,MvPolynomial.coeff_sub,
      MvPolynomial.coeff_X,MvPolynomial.coeff_X_pow]
    rw [ite_eq_left rfl, ite_eq_right (Ne.symm hd), sub_zero, mul_one]
  have hmem : Sigma.mk 0 d ∈ coeffIndex (gapFamily n s) := by
    have h : ((gapFamily n s).coeff 0).coeff d ≠ 0 := by simp [hc,hs]
    rw [coeffIndex,Finset.mem_sigma,mem_support_iff,MvPolynomial.mem_support_iff]
    exact ⟨fun e => h (by simp [e]),h⟩
  have imem : Sigma.mk n (0 : Fin 2 →₀ ℕ) ∈ coeffIndex (gapFamily n s) := by
    simp [coeffIndex,mem_support_iff,lead]
  let u : Fin 2 → ↥(coeffIndex (gapFamily n s)) := ![⟨_,hmem⟩,⟨_,imem⟩]
  have he : coeffTuple (gapFamily n s) ∘ u = ![-(s:ℚ),1] := by
    funext i
    fin_cases i
    · exact hc
    · change ((gapFamily n s).coeff n).coeff 0 = 1
      simp [lead]
  rw [polyHeight,Module.finrank_self,Nat.cast_one,div_one]
  refine le_trans ?_ (logHeight_comp_le u (coeffTuple (gapFamily n s)))
  rw [he,← logHeight₁_eq_logHeight,Rat.logHeight₁_eq_log_max]
  have hs' : 1 ≤ s.natAbs := Int.natAbs_pos.mpr hs
  simp [max_eq_left hs']

end RPH.Applications
