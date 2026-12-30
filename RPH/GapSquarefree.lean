module

public import RPH.GapHeight

@[expose] public section


/-! A squarefree factor and a uniform exponent cutoff. -/
noncomputable section
open Filter
namespace RPH.Applications
variable {x c : ℝ}

theorem squarefree_part {D : ℤ} (hD : 0 < D) :
    ∃ s b : ℤ, 0 < s ∧ Squarefree s ∧ D = s * b^2 := by
  obtain ⟨b,s,he,hs⟩ := exists_sq_mul_squarefree D
  rw [mul_comm] at he
  have hp : 0 < s := pos_of_mul_pos_left (he.symm ▸ hD : 0 < s * b^2) (sq_nonneg _)
  exact ⟨s,b,hp,hs,he.symm⟩

theorem squarefree_exponent (hx : 1 < x) (hc : 0 < c)
    {m : ℕ} (hm : 0 < m) {s b : ℤ} (hp : 0 < s) (hs : Squarefree s)
    (hb : gap x m = s*b^2) (hd : 0 < gap x m)
    (hl : c*m < Real.log |(s:ℝ)|)
    {y : ℤ} {n : ℕ} (hn : 2 ≤ n) (he : gap x m = y^n) :
    s ∣ y ∧ (n:ℝ) ≤ ((m:ℝ)*Real.log x + Real.log 2) / (c*m) := by
  have hn0 : 0 < n := by omega
  have hy : y ≠ 0 := by
    rintro rfl
    rw [he,zero_pow hn0.ne'] at hd
    exact (lt_irrefl _ hd)
  have sd : s ∣ y := (hs.dvd_pow_iff_dvd hn0.ne').mp ⟨b^2,he.symm.trans hb⟩
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hle : |(s:ℝ)| ≤ |(y:ℝ)| := by
    have hh : |s| ≤ |y| := by
      rw [abs_of_pos hp]
      apply Int.le_of_dvd (abs_pos.mpr hy)
      rcases le_total 0 y with h|h
      · rwa [abs_of_nonneg h]
      · rw [abs_of_nonpos h]; exact dvd_neg.mpr sd
    exact_mod_cast hh
  have hlog := hl.trans_le (Real.log_le_log (abs_pos.mpr (by exact_mod_cast hp.ne')) hle)
  have habs : |(y:ℝ)|^n < 2*x^m := by
    rw [← abs_pow,← Int.cast_pow,← he,abs_of_nonneg (by exact_mod_cast (gap_bounds hx m).1)]
    exact (gap_bounds hx m).2
  have hyp : 0 < |(y:ℝ)| := abs_pos.mpr (by exact_mod_cast hy)
  have hx' : 0 < x := by linarith
  have hu := Real.log_lt_log (pow_pos hyp n) habs
  rw [Real.log_pow,Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hu
  rw [add_comm] at hu
  exact ⟨sd,(le_div_iff₀ (mul_pos hc hm')).mpr
    (le_of_lt ((mul_lt_mul_of_pos_left hlog (by exact_mod_cast hn0 : 0 < (n:ℝ))).trans hu))⟩

end RPH.Applications
