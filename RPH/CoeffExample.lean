module

public import RPH.CoeffApply
public import RPH.Visits
public import RPH.EdgeQuadratic

@[expose] public section


/-! A quartic base for which two adjacent coordinates pass the test,
and three adjacent coordinates split into even and odd times. -/
noncomputable section
open scoped Classical
open IntermediateField Module
namespace RPH.Coeff

def quarticBase : ℝ := √(1+√3)

theorem quarticBase_sq : quarticBase ^ 2 = 1+√3 := Real.sq_sqrt (by positivity)

theorem quarticBase_large : 1 < quarticBase := by
  nlinarith [quarticBase_sq,Edge.sqrt_three.large, show 0 ≤ quarticBase from Real.sqrt_nonneg _]

theorem quarticBase_alg : IsAlgebraic ℚ quarticBase := by
  apply IsAlgebraic.of_pow (show 0 < 2 by decide)
  rw [quarticBase_sq]
  exact Edge.sqrt_three.algebraic

theorem quarticBase_outside : quarticBase ∉ ℚ⟮(1+√3 : ℝ)⟯ := by
  intro h
  let x : ℚ⟮(1+√3 : ℝ)⟯ := ⟨quarticBase,h⟩
  have he : x^2 = AdjoinSimple.gen ℚ (1+√3 : ℝ) := Subtype.ext quarticBase_sq
  have hn := congrArg (Algebra.norm ℚ) he
  rw [map_pow,Edge.sqrt_three_data.2.2.2] at hn
  linarith [sq_nonneg (Algebra.norm ℚ x)]

theorem quarticBase_type :
    Main.Pisot (quarticBase^2) ∧ Main.threshold_rank (quarticBase^2) = 2 := by
  rw [quarticBase_sq]
  obtain ⟨L,_,_,_,s,b,hb⟩ := Frame.field_of_algebraic (fun _ : Fin 1 => 1+√3)
    (fun _ => Edge.sqrt_three.algebraic)
  have he : s (b 0) = (↑(1+√3 : ℝ):ℂ) := hb 0
  have H := Main.types he Edge.sqrt_three.large
  have hi := (Edge.lift_integral he).mpr Edge.sqrt_three_data.1
  have hs : Edge.Small s (b 0) := fun σ h => (Edge.sqrt_three_conjugate he σ h).2.le
  have hc : ¬ Edge.Circle s (b 0) := by
    rintro ⟨σ,hσ⟩
    by_cases h : σ (b 0) = b 0
    · rw [h] at hσ
      exact (Edge.lift_norm he Edge.sqrt_three.large).ne' hσ
    · exact (Edge.sqrt_three_conjugate he σ h).2.ne hσ
  have ht : ¬ Main.Salem (1+√3) := fun h => hc (H.2.mp h).2.2
  exact ⟨H.1.mpr ⟨hi,hs,hc⟩, by
    simp [Main.threshold_rank,ht,Edge.sqrt_three_nonunit,Edge.sqrt_three_data.2.2.1]⟩

theorem quarticBase_first : First quarticBase 2 := by
  refine ⟨⟨by decide, Or.inl quarticBase_type.1⟩,?_⟩
  rintro n ⟨hn,he⟩
  by_contra! hn'
  obtain rfl : n = 1 := by omega
  simp only [pow_one] at he
  obtain ⟨L,_,_,_,s,b,hb⟩ := Frame.field_of_algebraic (fun _ : Fin 1 => quarticBase)
    (fun _ => quarticBase_alg)
  have e : s (b 0) = (quarticBase:ℂ) := hb 0
  have ht := Main.types e quarticBase_large
  have hs : Edge.Small s (b 0) := he.elim (fun h => (ht.1.mp h).2.1)
    (fun h => (ht.2.mp h).2.1)
  have hd := Edge.power_degree (Edge.lift_norm e quarticBase_large) hs (by decide : 0 < 2)
  rw [Edge.lift_minpoly (Edge.lift_pow e 2),Edge.lift_minpoly e,quarticBase_sq] at hd
  have hi := quarticBase_alg.isIntegral
  let := adjoin.finiteDimensional hi
  have hs' : ℚ⟮(1+√3 : ℝ)⟯ ≤ ℚ⟮quarticBase⟯ := by
    apply adjoin_simple_le_iff.mpr
    rw [←quarticBase_sq]
    exact pow_mem (mem_adjoin_simple_self _ _) _
  have hq : ℚ⟮(1+√3 : ℝ)⟯ = ℚ⟮quarticBase⟯ := eq_of_le_of_finrank_eq hs' (by
    rw [adjoin.finrank hi,adjoin.finrank Edge.sqrt_three.algebraic.isIntegral,hd])
  exact quarticBase_outside (by rw [hq]; exact mem_adjoin_simple_self _ _)

theorem quarticBase_degree : (minpoly ℚ quarticBase).natDegree = 4 := by
  rw [degree quarticBase_large quarticBase_alg quarticBase_first,quarticBase_sq,
    Edge.sqrt_three_data.2.2.1]

theorem quarticBase_two : good quarticBase (adjacent quarticBase 2) := by
  rw [adjacent_finite quarticBase_large quarticBase_alg quarticBase_first (by decide),
    quarticBase_type.2]

theorem quarticBase_three : independent (adjacent quarticBase 3) := by
  rw [adjacent, linear_independent, powers_independent quarticBase_alg, quarticBase_degree]
  decide

theorem quarticBase_ranks :
    finrank ℚ (space quarticBase (adjacent quarticBase 3) 2 0) = 2 ∧
    finrank ℚ (space quarticBase (adjacent quarticBase 3) 2 1) = 1 := by
  have he := adjacent_rank quarticBase_large quarticBase_alg quarticBase_first
    (show 3 ≤ (minpoly ℚ quarticBase).natDegree by rw [quarticBase_degree]; decide)
  rw [he,he]
  decide

theorem quarticBase_rate :
    Visits.rate 2 (fun c => finrank ℚ (space quarticBase (adjacent quarticBase 3) 2 c)
      < Main.threshold_rank (quarticBase^2)) = 1 / 2 := by
  norm_num [Visits.rate,Visits.bad,show Finset.range 2 = {0,1} by decide,Finset.filter_insert,
    quarticBase_ranks.1, quarticBase_ranks.2, quarticBase_type.2]

theorem quarticBase_bad : ¬ good quarticBase (adjacent quarticBase 3) := by
  intro H
  have h := H.2 2 quarticBase_first 0 (by decide)
  rw [quarticBase_ranks.1,quarticBase_type.2] at h
  exact (lt_irrefl _) h

theorem three_halves_dependent : ¬ independent (adjacent (3/2) 2) := by
  rw [adjacent,linear_independent,Fintype.linearIndependent_iff]
  intro H
  have hh := H ![3,-2] (by norm_num [Fin.sum_univ_two,Algebra.smul_def]) 0
  norm_num at hh

theorem three_halves_bound (m : ℕ) :
    |2 * ⌊((3:ℝ)/2)^(m+1)⌋ - 3 * ⌊((3:ℝ)/2)^m⌋| ≤ 2 := by
  let t := ((3:ℝ)/2)^m
  rw [pow_succ]
  change |2*⌊t*(3/2)⌋ - 3*⌊t⌋| ≤ 2
  have ha := Int.floor_le t
  have hb := Int.lt_floor_add_one t
  have hc := Int.floor_le (t*(3/2))
  have hd := Int.lt_floor_add_one (t*(3/2))
  have he : |2*(⌊t*(3/2)⌋:ℝ) - 3*(⌊t⌋:ℝ)| < 3 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have he' : |2*⌊t*(3/2)⌋ - 3*⌊t⌋| < 3 := by exact_mod_cast he
  omega

end RPH.Coeff
