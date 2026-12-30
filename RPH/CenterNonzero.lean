module

public import RPH.CenterRoots

@[expose] public section


/-! Control of nonzero coefficients and the specialization of the
resultant for arbitrary centres. -/
noncomputable section
open Polynomial Filter
open scoped Classical
namespace RPH
variable {k : ℕ}

def MovingNonzeroAt (a : ℕ → Fin k → ℝ) : Prop :=
  ∀ B D : ℕ, 1 ≤ B → 1 ≤ D → ∃ η : ℝ, 0 < η ∧ ∀ᶠ m : ℕ in atTop,
    ∀ (z : Fin k → ℤ) (K : Type) [Field K] [NumberField K] (A : Params k K),
      Module.finrank ℚ K ≤ B → A.totalDegree ≤ D → A ≠ 0 →
      costAt a m z (C A) ≤ η*m → MvPolynomial.eval (fun i => (z i : K)) A ≠ 0

theorem regular_of_nonzeroAt {a : ℕ → Fin k → ℝ} (hn : MovingNonzeroAt a)
    (hb : ∀ B D, 1 ≤ B → 1 ≤ D → ResultantBounds k B D) : RegularSpecializationsAt a := by
  intro B D hB hD
  obtain ⟨D', hD', H, hH, hcert⟩ := hb B D hB hD
  obtain ⟨η,hη,hN⟩ := hn B D' hB hD'
  have hH' : 0 < H := by linarith
  refine ⟨η/2/H,by positivity,?_⟩
  filter_upwards [hN,eventual_linear_bound H (half_pos hη)] with m hm hlarge
  intro z K fld num F hf hc
  obtain ⟨hdegree,hheight⟩ := hcert K F hf
  apply (certificate_test F (MvPolynomial.eval (fun i => (z i : K))) hf.2.1).mp
  apply hm z K _ hf.1 hdegree (certificate_ne F hf.2.1 hf.2.2.2.2)
  have hu := mul_le_mul_of_nonneg_left hc hH'.le
  rw [← mul_assoc, mul_div_cancel₀ _ hH'.ne'] at hu
  have h₁ := mul_le_mul_of_nonneg_right hH (logDisc_nonneg K)
  have h₂ := mul_le_mul_of_nonneg_right hH (logErrorAt_nonneg a m z)
  unfold costAt at *
  linarith

namespace Bounds

theorem nonvanishingAt {a : ℕ → Fin k → ℝ} (hr : RootExclusionAt a) : MovingNonzeroAt a := by
  intro B D hB _
  let T : Unit → Template k (Index k) := fun _ => X^(D+1) - input k D
  obtain ⟨D',hD',H,hH,ht⟩ := uniform T
  obtain ⟨η,hη,hN⟩ := hr B D' hB hD'
  have hH' : 0 < H := by linarith
  refine ⟨η/2/H,by positivity,?_⟩
  filter_upwards [hN,eventual_linear_bound H (half_pos hη)] with m hm hlarge
  intro z K fld num A hb hd ha hc hz
  have hn : C A ≠ 0 := C_ne_zero.mpr ha
  have hp := inv_ne_zero (pivot_ne hn)
  let P : Params k K := (pivot (C A))⁻¹ • A
  have he : normalized (C A) = C P := smul_C _ _
  have hp' : P ≠ 0 := smul_ne_zero hp ha
  have hP : P.totalDegree ≤ D := by
    simpa only [P,MvPolynomial.totalDegree,MvPolynomial.support_smul_eq hp] using hd
  have hz' : MvPolynomial.eval (fun i => (z i : K)) P = 0 := by
    simp only [P,MvPolynomial.smul_eq_C_mul,map_mul,hz,mul_zero]
  have hi := apply_input (normalized (C A)) ((normalized_degree hn).trans_le
    ((degree_C A).trans_le hd))
  have h := ht K (C A) hn ()
  dsimp only [T,applyAt] at h
  unfold applyAt at hi
  rw [Polynomial.map_sub,Polynomial.map_pow,map_X,hi,he] at h
  have hs : (generic (X^(D+1) - C P)).Separable := by
    rw [generic,Polynomial.map_sub,Polynomial.map_pow,map_X,map_C]
    exact separable_X_pow_sub_C _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero D))
      (mt IsFractionRing.to_map_eq_zero_iff.mp hp')
  have hdeg : 1 ≤ (X^(D+1) - C P).natDegree := by rw [natDegree_X_pow_sub_C];omega
  apply hm z K _ ⟨hb,hdeg,natDegree_le_totalDegree _,h.1,hs⟩
    (monic_X_pow_sub_C P (Nat.succ_ne_zero _)) (not_power P hp' hP z hz') _ 0
  · rw [IsRoot.def,specialize,Polynomial.map_sub,Polynomial.map_pow,map_X,map_C,eval_sub,
      eval_pow,eval_X,eval_C,zero_pow (Nat.succ_ne_zero _),hz',sub_zero]
  have hu := mul_le_mul_of_nonneg_left hc hH'.le
  rw [← mul_assoc,mul_div_cancel₀ _ hH'.ne'] at hu
  have h₁ := mul_le_mul_of_nonneg_right hH (logDisc_nonneg K)
  have h₂ := mul_le_mul_of_nonneg_right hH (logErrorAt_nonneg a m z)
  unfold costAt at *
  linarith [h.2]

end Bounds
end RPH
