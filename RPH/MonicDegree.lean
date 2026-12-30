module

public import RPH.ResultantEstimate
public import RPH.TraceEstimate
public import RPH.Limits
public import Mathlib.RingTheory.Polynomial.IntegralNormalization

@[expose] public section


/-! Total degree and scalar heights for the monic model of Section 7.2. -/
noncomputable section
open Polynomial Height
open scoped Classical
namespace RPH.Bounds
variable {k D : ℕ} {K : Type} [Field K]

/-- In the coefficient of H^i each factor from the leading term costs at
most D − d in Y-degree. Missing coefficients do not enter the supremum. -/
theorem integral_degree {F : Family k K} (hp : 1 ≤ F.natDegree) (hD : totalDegree F ≤ D) :
    totalDegree F.integralNormalization ≤ F.natDegree * D := by
  have hn : F ≠ 0 := fun h => (Nat.ne_of_gt hp) (by rw [h,natDegree_zero])
  have h (i : ℕ) (hi : i ∈ F.support) : i + (F.coeff i).totalDegree ≤ D :=
    (Finset.le_sup (f := fun j => j + (F.coeff j).totalDegree) hi).trans hD
  have hd := h _ (natDegree_mem_support_of_nonzero hn)
  have hl : F.leadingCoeff.totalDegree ≤ D - F.natDegree := by
    rw [leadingCoeff]
    omega
  apply Finset.sup_le
  intro i hi
  have hc := h i (support_integralNormalization_subset hi)
  by_cases he : i = F.natDegree
  · rw [he,integralNormalization_coeff_natDegree hn,MvPolynomial.totalDegree_one,add_zero]
    exact le_trans (by omega : F.natDegree ≤ D) (Nat.le_mul_of_pos_left D hp)
  rw [integralNormalization_coeff_ne_natDegree he]
  have hpow := (MvPolynomial.totalDegree_pow F.leadingCoeff (F.natDegree - 1 - i)).trans
    (Nat.mul_le_mul_left _ hl)
  calc
    _ ≤ i + ((F.coeff i).totalDegree + (F.natDegree - 1 - i) * (D - F.natDegree)) :=
      Nat.add_le_add_left ((MvPolynomial.totalDegree_mul _ _).trans
        (Nat.add_le_add_left hpow _)) _
    _ ≤ D + (F.natDegree - 1) * D := by
      rw [← add_assoc]
      exact Nat.add_le_add hc (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
    _ = _ := by rw [Nat.sub_mul,one_mul,Nat.add_sub_of_le (Nat.le_mul_of_pos_left D hp)]

theorem monic_degree {F : Family k K} (hp : 1 ≤ F.natDegree) (hD : totalDegree F ≤ D) :
    totalDegree (normalized F).integralNormalization ≤ F.natDegree * D := by
  have hn : F ≠ 0 := fun h => (Nat.ne_of_gt hp) (by rw [h,natDegree_zero])
  have he := normalized_nat hn
  exact (integral_degree (hp.trans_eq he.symm) ((normalized_degree hn).trans_le hD)).trans_eq
    (congrArg (· * D) he)

/-- Fix the actual H-degree before evaluating the universal polynomial.
The coefficient at that degree must become 1 even if d < D. -/
def monicTemplate (k D d : ℕ) : Template k (Index k) :=
  let p := input k D
  ∑ i ∈ Finset.range (d+1), monomial i
    (if i = d then 1 else p.coeff i * p.coeff d ^ (d - 1 - i))

theorem monic_at {F : Family k K} (hn : F ≠ 0) (hD : totalDegree F ≤ D) :
    applyAt (monicTemplate k D F.natDegree) (coordinates (normalized F)) =
      (normalized F).integralNormalization := by
  have h := apply_input (normalized F) ((normalized_degree hn).trans_le hD)
  have hne : normalized F ≠ 0 := smul_ne_zero (inv_ne_zero (pivot_ne hn)) hn
  unfold applyAt at h
  conv_rhs => rw [as_sum_range (normalized F).integralNormalization]
  simp only [applyAt,monicTemplate,natDegree_integralNormalization,normalized_nat hn,
    Polynomial.map_sum,map_monomial]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = F.natDegree
  · rw [ite_eq_left hi,map_one,hi,← normalized_nat hn,integralNormalization_coeff_natDegree hne]
  rw [ite_eq_right hi,_root_.map_mul,map_pow,← coeff_map,← coeff_map,h,
    integralNormalization_coeff_ne_natDegree (by rwa [normalized_nat hn]),
    leadingCoeff,normalized_nat hn]

theorem monic_height (k D : ℕ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ (K : Type) [Field K] [NumberField K] (F : Family k K),
      F ≠ 0 → totalDegree F ≤ D →
      polyHeight (normalized F).integralNormalization ≤ H * (polyHeight F + 1) := by
  obtain ⟨_,_,H,hH,h⟩ := uniform (fun d : Fin (D+1) => monicTemplate k D d.val)
  refine ⟨H,hH,?_⟩
  intro K fld num F hn hD
  let d : Fin (D+1) := ⟨F.natDegree, Nat.lt_succ_of_le ((natDegree_le_totalDegree F).trans hD)⟩
  have ht := (h K F hn d).2
  dsimp only [d] at ht
  rwa [monic_at hn hD] at ht

theorem monic_scalar_height [NumberField K] {F : Family k K} (hn : F ≠ 0)
    (i : ℕ) (u : Fin k →₀ ℕ) :
    logHeight₁ (((normalized F).integralNormalization.coeff i).coeff u) / Module.finrank ℚ K ≤
      polyHeight (normalized F).integralNormalization := by
  have hne : normalized F ≠ 0 := smul_ne_zero (inv_ne_zero (pivot_ne hn)) hn
  have hm := monic_integralNormalization hne
  have h := normalized_bound hm.ne_zero i u
  rw [Trace.normalized_monic hm] at h
  exact div_le_div_of_nonneg_right h (by positivity)

/-- The field and both coefficient indices may vary with the observation time. -/
theorem monic_sublinear {m : ℕ → ℕ} (hm : StrictMono m)
    {L : ℕ → Type} [∀ j, Field (L j)] [∀ j, NumberField (L j)]
    {F : ∀ j, Family k (L j)} (hn : ∀ j, F j ≠ 0) (hD : ∀ j, totalDegree (F j) ≤ D)
    (hh : Sublinear m (fun j => polyHeight (F j))) :
    Sublinear m (fun j => polyHeight (normalized (F j)).integralNormalization) ∧
      ∀ (i : ℕ → ℕ) (u : ℕ → Fin k →₀ ℕ), Sublinear m (fun j =>
        logHeight₁ (((normalized (F j)).integralNormalization.coeff (i j)).coeff (u j)) /
          Module.finrank ℚ (L j)) := by
  obtain ⟨H,_,h⟩ := monic_height k D
  have hb : Sublinear m (fun j => polyHeight (normalized (F j)).integralNormalization) :=
    ((hh.add (sublinear_const hm 1)).const_mul H).mono
      (fun _ => polyHeight_nonneg _) (fun j => h _ _ (hn j) (hD j))
  exact ⟨hb,fun i u => hb.mono (fun j => by positivity)
    (fun j => monic_scalar_height (hn j) (i j) (u j))⟩

end RPH.Bounds
