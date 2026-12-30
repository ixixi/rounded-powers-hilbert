module

public import RPH.GapSquarefree
public import RPH.FixedSpecialization

@[expose] public section


/-! The squarefree-part exclusion and the consequences of the threshold
for two consecutive powers. -/
noncomputable section
open Filter RPH.Series RPH.Covers RPH.Specialization
namespace RPH.Applications
variable {x : ℝ}

theorem squarefree_bound (hx : 1 < x) (U : Uniform (consecutive x 2)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, 1 < gap x m ∧ ∃ s b : ℤ, 0 < s ∧
      Squarefree s ∧ gap x m = s*b^2 ∧ c*m < Real.log (s:ℝ) ∧
      ∀ y : ℤ, ∀ n : ℕ, 2 ≤ n → gap x m = y^n →
        s ∣ y ∧ (n:ℝ) ≤ (m*Real.log x + Real.log 2) / (c*m) := by
  obtain ⟨c,hc,h⟩ := squarepart_growth U
  refine ⟨c,hc,?_⟩
  filter_upwards [h,fixed_power U 2 le_rfl,eventually_gt_atTop 0] with m h1 h2 hm
  have hz := (gap_bounds hx m).1
  have hd : 1 < gap x m := by
    have h0 := h2 0
    have h1 := h2 1
    simp only [zero_pow (by decide : 2 ≠ 0),one_pow] at h0 h1
    omega
  obtain ⟨s,b,hp,hs,hb⟩ := squarefree_part (by omega : 0 < gap x m)
  have hl := h1 s b hp.ne' hb
  exact ⟨hd,s,b,hp,hs,hb,by simpa only [abs_of_pos (show 0 < (s:ℝ) by positivity)] using hl,
    fun _ _ hn he => squarefree_exponent hx hc hm hp hs hb (by omega) hl hn he⟩

theorem exclusion_squarefree (hx : 1 < x) (U : Uniform (consecutive x 2)) :
    ∀ᶠ m : ℕ in atTop, ∀ y : ℤ, ∀ n : ℕ, 2 ≤ n → gap x m ≠ y^n := by
  obtain ⟨c,hc,h⟩ := squarefree_bound hx U
  obtain ⟨B,hB⟩ := exists_nat_gt ((Real.log 2 + Real.log x)/c)
  have hsmall : ∀ᶠ m : ℕ in atTop, ∀ n ∈ Finset.Icc 2 B, ∀ y : ℤ, gap x m ≠ y^n :=
    (eventually_all_finset _).mpr fun n hn => fixed_power U n (Finset.mem_Icc.mp hn).1
  filter_upwards [h,hsmall,eventually_ge_atTop 1] with m hm hs hm1
  intro y n hn he
  obtain ⟨_,_,_,_,_,_,_,h'⟩ := hm
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have hpos : (0:ℝ) < m := by linarith
  have he' := (le_div_iff₀ (mul_pos hc hpos)).mp (h' y n hn he).2
  have hB' := mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp hB) hpos
  have hh := mul_le_mul_of_nonneg_left hm' (Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num))
  have hl : (n:ℝ) < B := lt_of_mul_lt_mul_right
    (show (n:ℝ)*(c*m) < B*(c*m) by linarith) (mul_pos hc hpos).le
  exact hs n (Finset.mem_Icc.mpr ⟨hn,le_of_lt (by exact_mod_cast hl)⟩) y he

theorem gap_threshold (hx : 1 < x) (ha : IsAlgebraic ℚ x) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (g : Frame (consecutive x 2) L)
      (t : L), g.incl t = x ∧
      (0 < Rank.collapse g.incl t → 2 * Rank.collapse g.incl t ∣ g.M) ∧
      (BelowThreshold g.incl t 2 → Purity g.s → PoleBound g → EtaleSplits g.s →
       (∀ᶠ m : ℕ in atTop, ∀ y : ℤ, ∀ n : ℕ, 2 ≤ n → gap x m ≠ y^n) ∧
       (∀ᶠ m : ℕ in atTop, ∀ j : ℕ, gap x m ≠ (Nat.fib j:ℤ)) ∧
       ∀ P : Polynomial ℚ, 2 ≤ P.natDegree → ∀ᶠ m : ℕ in atTop, ∀ y : ℚ, (gap x m : ℚ) ≠ P.eval y) := by
  obtain ⟨L,_,_,g,t,he,hd,h⟩ := Specialization.threshold hx ha (k := 2) (by decide)
  refine ⟨L,inferInstance,inferInstance,g,t,he,hd,fun hT hp hb hs => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := h hp hb hs _ (boundedRounding_floor _)
  have hu := h₃.mp (h₂.mp (h₁.mp hT))
  exact ⟨exclusion_squarefree hx hu,no_fibonacci hu,no_polynomial_values hu⟩

end RPH.Applications
