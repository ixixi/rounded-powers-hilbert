module

public import RPH.SmallBasis

@[expose] public section


/-! Packing disjoint half-unit balls in the span of lattice differences. -/
noncomputable section
open MeasureTheory Module Set Metric
open scoped Classical ENNReal
namespace RPH.BasisVolume
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem packing (S : Finset I) (v : I → E) {T : ℝ} (hT : 1 ≤ T)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ dist (v i) (v j))
    (hb : ∀ i ∈ S, ‖v i‖ ≤ 2*T) :
    (S.card : ℝ) ≤ (5*T)^(finrank ℝ E) := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  have hp : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hd : (S : Set I).PairwiseDisjoint (fun i => ball (v i) (1/2)) := by
    intro i hi j hj hn
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have h := dist_triangle (v i) z (v j)
    rw [mem_ball,dist_comm] at hz
    rw [mem_ball] at hz'
    linarith [hs i hi j hj hn]
  have hu : (⋃ i ∈ S, ball (v i) (1/2)) ⊆ ball 0 ((5*T)*(1/2)) := by
    intro z hz
    obtain ⟨i,hi,hz⟩ := mem_iUnion₂.mp hz
    rw [mem_ball] at hz ⊢
    have hi' := dist_triangle z (v i) 0
    rw [dist_zero_right (v i)] at hi'
    linarith [hb i hi]
  have he := measure_mono (μ := μ) hu
  rw [measure_biUnion_finset hd (fun _ _ => measurableSet_ball),
    Measure.addHaar_ball_mul_of_pos μ 0 (by positivity : 0 < 5*T)] at he
  simp_rw [Measure.addHaar_ball_center μ,Finset.sum_const,nsmul_eq_mul] at he
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ (5*T)^(finrank ℝ E)),
    ENNReal.ofReal_natCast]
  exact (ENNReal.mul_le_mul_iff_left
    (measure_ball_pos μ 0 (by norm_num : (0 : ℝ) < 1/2)).ne' measure_ball_ne_top).mp he

theorem spans (S : Finset I) (v : I → E) (z : E) {T : ℝ} (hT : 1 ≤ T)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ dist (v i) (v j))
    (hb : ∀ i ∈ S, dist z (v i) < T)
    (hc : (5*T)^(finrank ℝ E - 1) < (S.card : ℝ))
    (W : Submodule ℝ E) (hw : ∀ i ∈ S, ∀ j ∈ S, v i - v j ∈ W) : W = ⊤ := by
  by_contra h
  have hp : 0 < T := lt_of_lt_of_le zero_lt_one hT
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < S.card from
    by exact_mod_cast lt_trans (by positivity : 0 < (5*T)^(finrank ℝ E - 1)) hc)
  let u (i : I) : W := if hi : i ∈ S then ⟨v i - v a,hw i hi a ha⟩ else 0
  have hu (i : I) (hi : i ∈ S) : (u i : E) = v i - v a := by simp only [u,dite_eq_left hi]
  have hs' : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ dist (u i) (u j) := by
    intro i hi j hj hn
    change 1 ≤ dist (u i : E) (u j : E)
    rw [hu i hi,hu j hj,dist_sub_right]
    exact hs _ hi _ hj hn
  have hb' : ∀ i ∈ S, ‖u i‖ ≤ 2*T := by
    intro i hi
    rw [← Submodule.norm_coe,hu _ hi,← dist_eq_norm]
    have he := dist_triangle (v i) z (v a)
    rw [dist_comm (v i) z] at he
    linarith [hb _ hi,hb a ha]
  exact hc.not_ge ((packing S u hT hs' hb').trans
    (pow_le_pow_right₀ (by linarith : 1 ≤ 5*T) (by have := Submodule.finrank_lt h; omega)))

end RPH.BasisVolume
