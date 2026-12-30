module

public import RPH.SimplePrimeEvalFamily
public import RPH.ModelHeightBounds

@[expose] public section


/-! For bounded total degree the coefficientwise height hypothesis is
equivalent to the estimate on the largest absolute coefficient. -/
noncomputable section
open RPH.Bounds
open scoped Classical
namespace RPH.SimplePrime
variable {k D : ℕ}

def coefficientLog (G : MvPolynomial (Fin k) ℤ) : ℝ :=
  Real.log (max ((G.support.sup (fun i => (G.coeff i).natAbs) : ℕ) : ℝ) 1)

theorem coeff_small_iff (G : ℕ → MvPolynomial (Fin k) ℤ)
    (hd : ∀ n, (G n).totalDegree ≤ D) :
    Sublinear id (fun n => coefficientLog (G n)) ↔
      ∀ i, Sublinear id (fun n => Real.log (max |((G n).coeff i : ℝ)| 1)) := by
  have ha (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  have hn (n : ℕ) (i : Fin k →₀ ℕ) : 0 ≤ Real.log (max |((G n).coeff i : ℝ)| 1) :=
    Real.log_nonneg (le_max_right _ _)
  constructor
  · intro h i
    refine h.mono (fun n => hn n i) (fun n => ?_)
    apply Real.log_le_log (lt_max_of_lt_right zero_lt_one)
    refine max_le_max ?_ (le_refl _)
    have hi : ((G n).coeff i).natAbs ≤ (G n).support.sup (fun i => ((G n).coeff i).natAbs) := by
      by_cases hm : i ∈ (G n).support
      · exact Finset.le_sup (f := fun i => ((G n).coeff i).natAbs) hm
      · rw [MvPolynomial.notMem_support_iff.mp hm,Int.natAbs_zero]
        exact Nat.zero_le _
    simpa only [ha] using (Nat.cast_le (α := ℝ)).mpr hi
  intro h
  have hs := ModelHeight.sum_small (f := fun (i : ↥(box k D)) n =>
    Real.log (max |((G n).coeff i.val : ℝ)| 1)) (fun i => h i.val)
  refine hs.mono (fun _ => Real.log_nonneg (le_max_right _ _)) (fun n => ?_)
  by_cases hu : (G n).support.Nonempty
  · obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup _ hu (fun i => ((G n).coeff i).natAbs)
    have hb := integer_box ℚ (hd n)
    rw [MvPolynomial.support_map_of_injective (G n) (show
      Function.Injective (algebraMap ℤ ℚ) from Int.cast_injective)] at hb
    rw [coefficientLog,he,ha]
    exact Finset.single_le_sum (f := fun j : ↥(box k D) =>
      Real.log (max |((G n).coeff j.val : ℝ)| 1)) (fun _ _ => hn _ _)
      (Finset.mem_univ ⟨i,hb hi⟩)
  rw [coefficientLog,Finset.not_nonempty_iff_eq_empty.mp hu,Finset.sup_empty]
  change Real.log (max ((0 : ℕ) : ℝ) 1) ≤ _
  rw [Nat.cast_zero,max_eq_right zero_le_one,Real.log_one]
  exact Finset.sum_nonneg fun _ _ => hn _ _

end RPH.SimplePrime
