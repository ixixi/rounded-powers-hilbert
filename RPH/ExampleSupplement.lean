module

public import RPH.CoeffExample
public import RPH.CoeffCriterion

@[expose] public section


/-! The negative conjugate of the quartic base. The norm obstruction
gives the degree before the first exceptional exponent is known. -/
noncomputable section
open Polynomial IntermediateField
namespace RPH.Coeff

theorem quarticBase_minpoly :
    minpoly ℚ quarticBase = X^4 + (-(C 2 * X^2) - C 2) := by
  have hi := quarticBase_alg.isIntegral
  let := adjoin.finiteDimensional hi
  have hs : ℚ⟮(1+√3 : ℝ)⟯ ≤ ℚ⟮quarticBase⟯ := by
    apply adjoin_simple_le_iff.mpr
    rw [← quarticBase_sq]
    exact pow_mem (mem_adjoin_simple_self _ _) _
  have hdiv := finrank_dvd_of_le_right hs
  have hn : ¬ Module.finrank ℚ ℚ⟮quarticBase⟯ ≤ Module.finrank ℚ ℚ⟮(1+√3 : ℝ)⟯ := by
    intro he
    exact quarticBase_outside (by
      rw [eq_of_le_of_finrank_le hs he]
      exact mem_adjoin_simple_self _ _)
  rw [adjoin.finrank hi, adjoin.finrank Edge.sqrt_three.algebraic.isIntegral,
    Edge.sqrt_three_data.2.2.1] at hdiv hn
  apply Edge.exact_minpoly (monic_X_pow_add (by compute_degree!))
  · simp only [map_add,map_neg,map_sub,map_mul,map_pow,aeval_X,aeval_C]
    norm_num [show quarticBase^4 = (quarticBase^2)^2 by ring,quarticBase_sq]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  · have hd : (X^4 + (-(C 2 * X^2) - C 2) : ℚ[X]).natDegree = 4 := by compute_degree!
    rw [hd]
    omega

theorem quarticBase_degree_direct : (minpoly ℚ quarticBase).natDegree = 4 := by
  rw [quarticBase_minpoly]
  compute_degree!

theorem quarticBase_neg_conjugate :
    -(quarticBase : ℂ) ∈ (minpoly ℚ quarticBase).rootSet ℂ := by
  apply (mem_rootSet_of_ne (minpoly.ne_zero quarticBase_alg.isIntegral)).mpr
  have hp : aeval (quarticBase : ℂ) (minpoly ℚ quarticBase) = 0 := by
    let ι := IsScalarTower.toAlgHom ℚ ℝ ℂ
    change aeval (ι quarticBase) _ = 0
    rw [aeval_algHom_apply,minpoly.aeval,map_zero]
  rw [quarticBase_minpoly] at hp ⊢
  simpa only [map_add,map_sub,map_neg,map_mul,map_pow,aeval_X,aeval_C,neg_sq,
    show (-(quarticBase : ℂ))^4 = (quarticBase : ℂ)^4 by ring] using hp

theorem quarticBase_first_by_conjugate : First quarticBase 2 := by
  refine ⟨⟨by decide, Or.inl quarticBase_type.1⟩,?_⟩
  rintro n ⟨hn,he⟩
  by_contra! hn'
  obtain rfl : n = 1 := by omega
  simp only [pow_one] at he
  have hpos := zero_lt_one.trans quarticBase_large
  have hne : -(quarticBase : ℂ) ≠ quarticBase := by
    exact_mod_cast (show -quarticBase ≠ quarticBase by linarith)
  have hbig : 1 < ‖-(quarticBase : ℂ)‖ := by
    rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos]
    exact quarticBase_large
  exact hbig.not_ge (he.elim
    (fun h => (h.2.2 _ quarticBase_neg_conjugate hne).le)
    (fun h => h.2.2.1 _ quarticBase_neg_conjugate hne))

open RPH.Series RPH.VojtaUse

theorem quartic_frequency_by_conjugate
    (hpur : BranchPurity) (hc : Splitting.Comparison) (hs : OAI.NumberTheory.Vojta.Setup)
    (hv : Truncated) (hr : LogForm.RegularFactorial) {z : ℕ → Fin 3 → ℤ}
    (hz : BoundedRoundingAt (fun m i => quarticBase^(m+i.val)) z) :
    Visits.Maximum z (1/2) := by
  have hi : independent (adjacent quarticBase 3) := by
    rw [adjacent, linear_independent, powers_independent quarticBase_alg, quarticBase_degree_direct]
    decide
  rw [← adjacent_center quarticBase 3] at hz
  rw [← quarticBase_rate]
  exact frequency hpur hc hs hv hr quarticBase_large quarticBase_alg
    (fun _ i => quarticBase_alg.pow i.val) hi quarticBase_first_by_conjugate hz

end RPH.Coeff
