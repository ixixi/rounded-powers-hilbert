module

public import RPH.ParameterRationalField

@[expose] public section


/-! Coefficientwise expansion and the exact ideal of the closure
after change of constants. -/
noncomputable section
open Module MvPolynomial RPH.Parameters
open scoped Classical
namespace RPH.ParameterRational

variable {K I ι : Type} [Field K] [CharZero K]

theorem component_coeff (b : Basis I ℚ K) (i : I) (P : MvPolynomial ι K)
    (m : ι →₀ ℕ) :
    (component b i P).coeff m = b.coord i (P.coeff m) := by
  rw [component,coeff_sum,Finset.sum_eq_single m]
  · simp
  · intro j _ hj
    rw [coeff_monomial,ite_eq_right hj]
  · intro hm
    have he := not_ne_iff.mp (mt mem_support_iff.mpr hm)
    simp [he]

theorem expansion [Fintype I] (b : Basis I ℚ K) (P : MvPolynomial ι K) :
    ∑ i, C (b i) * MvPolynomial.map (algebraMap ℚ K) (component b i P) = P := by
  ext m
  rw [coeff_sum,← b.sum_repr (P.coeff m)]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_C_mul,coeff_map,component_coeff,Basis.coord_apply,mul_comm,Algebra.smul_def]

theorem ideal_extension (K : Type) [Field K] [NumberField K] (x : ℕ → ι → ℚ) :
    Ideal.map (MvPolynomial.map (algebraMap ℚ K)) (equations x) = equations (rows K x) := by
  apply le_antisymm
  · exact Ideal.map_le_iff_le_comap.mpr fun P hP => (map_mem K x P).mpr hP
  intro P hp
  let b := Module.finBasis ℚ K
  rw [← expansion b P]
  apply sum_mem
  intro i _
  exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ ((equations_iff b x P).mp hp i))

end RPH.ParameterRational
