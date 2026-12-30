module

public import RPH.SimplePrimeGapRates

@[expose] public section


/-! Passing back from powers of the exceptional base to the original
time variable. -/
noncomputable section
open NumberField Filter RPH.Applications
open scoped Classical Topology
namespace RPH.SimplePrime.Gap
variable {K : Type} [Field K] [NumberField K] {X : ℝ} {x : K} {h : ℕ}

def mainTerm (s : K →ₐ[ℚ] ℂ) (x : K) (X : ℝ) (h n : ℕ) : ℝ :=
  if h ∣ n then prediction s x (X^h) (n/h) else n * Real.log X

theorem gap_multiples (X : ℝ) (h n : ℕ) :
    gap X (h*n) = gap (X^h) n := by
  simp only [gap,← pow_mul]
  rw [mul_left_comm 2 h n]

theorem main_multiples (s : K →ₐ[ℚ] ℂ) (x : K) (X : ℝ) (hh : 0 < h) (n : ℕ) :
    mainTerm s x X h (h*n) = prediction s x (X^h) n := by
  rw [mainTerm,ite_eq_left (dvd_mul_right h n),Nat.mul_div_cancel_left _ hh]

theorem main_salem (s : K →ₐ[ℚ] ℂ) (x : K) (hh : 0 < h)
    (hs : Main.Salem (X^h)) (n : ℕ) :
    mainTerm s x X h n = n * Real.log X := by
  by_cases hd : h ∣ n
  · obtain ⟨n,rfl⟩ := hd
    rw [main_multiples _ _ _ hh,prediction_salem _ _ hs,Real.log_pow,Nat.cast_mul]
    ring
  · rw [mainTerm,ite_eq_right hd]

theorem merge (s : K →ₐ[ℚ] ℂ) (x : K) (hh : 0 < h) (U : ℤ → ℝ)
    (hon : Sublinear id (fun n => U (gap (X^h) n) - prediction s x (X^h) n))
    (hoff : Sublinear id (fun n => if h ∣ n then 0 else U (gap X n) - n * Real.log X)) :
    Sublinear id (fun n => U (gap X n) - mainTerm s x X h n) := by
  have hmod : Sublinear id (fun n => if h ∣ n then U (gap X n) - mainTerm s x X h n else 0) := by
    apply sublinear_residues hh
    intro c hc
    by_cases hz : c = 0
    · subst c
      simpa only [add_zero,ite_eq_left (dvd_mul_right h _),main_multiples s x X hh,gap_multiples]
        using! hon
    · have hn (n : ℕ) : ¬ h ∣ h*n+c := fun hd =>
        hc.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hz)
          ((Nat.dvd_add_right (dvd_mul_right h n)).mp hd))
      simpa only [ite_eq_right (hn _)] using! sublinear_const strictMono_id 0
  apply (hmod.add hoff).congr'
  filter_upwards with n
  by_cases hd : h ∣ n <;> simp [hd,mainTerm]

def FiniteFormula (s : K →ₐ[ℚ] ℂ) (x : K) (X : ℝ) (h : ℕ) : Prop :=
  Sublinear id (fun n => logR1 (gap X n) - mainTerm s x X h n) ∧
  Sublinear id (fun n => logsf (gap X n) - mainTerm s x X h n) ∧
  Sublinear id (fun n => lograd (gap X n) - mainTerm s x X h n) ∧
  (∀ᶠ n in atTop, 0 < gap X n) ∧
  (∀ᶠ n in atTop, ∃ p : ℕ, p.Prime ∧ (gap X n).natAbs.factorization p = 1) ∧
  ∀ᶠ n in atTop, ∀ y : ℤ, ∀ d : ℕ, 2 ≤ d → gap X n ≠ y ^ d

theorem lower [IsGalois ℚ K] (s : K →ₐ[ℚ] ℂ) (he : s x = ((X^h : ℝ) : ℂ))
    (hx : 1 < X) (hh : 0 < h) (ht : Main.Pisot (X^h) ∨ Main.Salem (X^h))
    (hrk : 2 < Main.threshold_rank (X^h)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n*C ≤ mainTerm s x X h n := by
  have hb := b_finite s he ht
  have hf : (Set.range (offsets (X^h) x)).Finite :=
    (hb.prod hb).subset (by rintro _ ⟨n,rfl⟩; exact ⟨Set.mem_range_self _,Set.mem_range_self _⟩)
  obtain ⟨C,hC,hC'⟩ := positive_min hf (A := rate s x (X^h))
    (fun i => slope_pos he ht hrk i.1 i.2)
  refine ⟨min (Real.log X) (C/h),lt_min (Real.log_pos hx) (by positivity),fun n => ?_⟩
  by_cases hd : h ∣ n
  · obtain ⟨n,rfl⟩ := hd
    rw [main_multiples _ _ _ hh]
    refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)) ?_
    rw [Nat.cast_mul]
    refine le_trans (le_of_eq ?_) (hC' n)
    have hh' : (h : ℝ) ≠ 0 := by positivity
    field_simp
  · rw [mainTerm,ite_eq_right hd]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)

theorem from_two_ranges [IsGalois ℚ K] (s : K →ₐ[ℚ] ℂ) (he : s x = ((X^h : ℝ) : ℂ))
    (hx : 1 < X) (hh : 0 < h) (ht : Main.Pisot (X^h) ∨ Main.Salem (X^h))
    (hrk : 2 < Main.threshold_rank (X^h))
    (hon : Formula s x (X^h))
    (hoff : Sublinear id (fun n => if h ∣ n then 0 else logR1 (gap X n) - n * Real.log X) ∧
      Sublinear id (fun n => if h ∣ n then 0 else logsf (gap X n) - n * Real.log X) ∧
      Sublinear id (fun n => if h ∣ n then 0 else lograd (gap X n) - n * Real.log X)) :
    FiniteFormula s x X h := by
  have h₁ := merge s x hh logR1 hon.1 hoff.1
  have hs := merge s x hh logsf hon.2.1 hoff.2.1
  have hr := merge s x hh lograd hon.2.2.1 hoff.2.2
  obtain ⟨C,hC,hC'⟩ := lower s he hx hh ht hrk
  have hp := simple_eventually hC (Eventually.of_forall hC') h₁
  refine ⟨h₁,hs,hr,?_,hp,hp.mono fun _ hn => not_power_of_simple hn⟩
  filter_upwards [hp] with n hn
  refine (gap_bounds hx n).1.lt_of_ne ?_
  intro hz
  obtain ⟨p,_,heq⟩ := hn
  simp [← hz] at heq

end RPH.SimplePrime.Gap
