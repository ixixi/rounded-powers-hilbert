module

public import RPH.BasisVolume

@[expose] public section


/-! The intermediate packing estimate in Section 7.2 before rounding
the ratio of radii up to 5T. We keep this ratio in the span argument. -/
noncomputable section
open MeasureTheory Module Set Metric
open scoped Classical ENNReal
namespace RPH.BasisVolume
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem packing_exact (S : Finset I) (v : I → E) {T : ℝ} (hT : 1 ≤ T)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ dist (v i) (v j))
    (hb : ∀ i ∈ S, ‖v i‖ ≤ 2*T) :
    (S.card : ℝ) ≤ (4*T+1)^(finrank ℝ E) := by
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
  have hu : (⋃ i ∈ S, ball (v i) (1/2)) ⊆ ball 0 ((4*T+1)*(1/2)) := by
    intro z hz
    obtain ⟨i,hi,hz⟩ := mem_iUnion₂.mp hz
    rw [mem_ball] at hz ⊢
    have hi' := dist_triangle z (v i) 0
    rw [dist_zero_right (v i)] at hi'
    linarith [hb i hi]
  have he := measure_mono (μ := μ) hu
  rw [measure_biUnion_finset hd (fun _ _ => measurableSet_ball),
    Measure.addHaar_ball_mul_of_pos μ 0 (by positivity : 0 < 4*T+1)] at he
  simp_rw [Measure.addHaar_ball_center μ,Finset.sum_const,nsmul_eq_mul] at he
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ (4*T+1)^(finrank ℝ E)),
    ENNReal.ofReal_natCast]
  exact (ENNReal.mul_le_mul_iff_left
    (measure_ball_pos μ 0 (by norm_num : (0 : ℝ) < 1/2)).ne' measure_ball_ne_top).mp he

theorem spans_exact (S : Finset I) (v : I → E) (z : E) {T : ℝ} (hT : 1 ≤ T)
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
  have hdim := Submodule.finrank_lt h
  have ht : 4*T + 1 ≤ 5*T := by linarith
  exact hc.not_ge ((packing_exact S u hT hs' hb').trans
    ((pow_le_pow_left₀ (by linarith : 0 ≤ 4*T+1) ht _).trans
      (pow_le_pow_right₀ (by linarith : 1 ≤ 5*T) (by omega))))

open NumberField NumberField.mixedEmbedding
open scoped Pointwise NNReal
variable {K : Type} [Field K] [NumberField K]

theorem bounded_span_exact {T : ℝ≥0} (ht : 1 ≤ T)
    (h : 5^(Module.finrank ℚ K - 1) * volume (ZSpan.fundamentalDomain (latticeBasis K)) <
      (T : ℝ≥0∞)) :
    Submodule.span ℝ {x : mixedSpace K | ∃ a : 𝓞 K,
      mixedEmbedding K (a : K) = x ∧ ‖x‖ ≤ 2 * (T : ℝ)} = ⊤ := by
  let r := Module.finrank ℚ K
  have hr : 0 < r := Module.finrank_pos
  let M := (5 * (T : ℝ≥0∞))^(r - 1)
  have ht' : 1 ≤ (T : ℝ) := by exact_mod_cast ht
  have hp : 0 < (T : ℝ≥0∞) := by exact_mod_cast (zero_lt_one.trans_le ht)
  have hb : M * volume (ZSpan.fundamentalDomain (latticeBasis K)) <
      volume (cube K T) := by
    rw [cube_measure]
    change (5 * (T : ℝ≥0∞))^(r-1) * _ < (T : ℝ≥0∞)^r
    rw [mul_pow,mul_comm (5^(r-1) : ℝ≥0∞),mul_assoc]
    conv_rhs => rw [← Nat.sub_add_cancel (show 1 ≤ r from hr),pow_succ]
    exact (ENNReal.mul_lt_mul_iff_right (pow_ne_zero (r - 1) hp.ne') (by finiteness)).mpr h
  have : VAddInvariantMeasure (mixedEmbedding.integerLattice K) (mixedSpace K) volume :=
    inferInstanceAs (VAddInvariantMeasure (mixedEmbedding.integerLattice K).toAddSubgroup (mixedSpace K) volume)
  have hF : volume (ZSpan.fundamentalDomain (latticeBasis K)) ≠ 0 :=
    (fundamentalDomain_integerLattice K).measure_ne_zero (by
      intro he
      have hh := measure_ball_pos volume (0 : mixedSpace K) zero_lt_one
      simp [he] at hh)
  have hf : volume (ZSpan.fundamentalDomain (latticeBasis K)) ≠ ⊤ := by
    rw [volume_fundamentalDomain_latticeBasis]; finiteness
  obtain ⟨z,S,hS,hz⟩ := average (fundamentalDomain_integerLattice K) (cube_measurable K T)
    (zero_le.trans_lt hb) (by rw [cube_measure]; finiteness) hF hf
  have hcard : M < (S.card : ℝ≥0∞) :=
    (lt_of_not_ge (fun ht => hb.not_ge ((ENNReal.div_le_iff hF hf).mp ht))).trans_le hS
  let v := (Subtype.val : mixedEmbedding.integerLattice K → mixedSpace K)
  have hc : (5*(T : ℝ))^(Module.finrank ℝ (mixedSpace K) - 1) < (S.card : ℝ) := by
    rw [mixedEmbedding.finrank]
    suffices ENNReal.ofReal ((5*(T : ℝ))^(Module.finrank ℚ K - 1)) < ENNReal.ofReal (S.card : ℝ) from
      lt_of_not_ge (fun h => this.not_ge (ENNReal.ofReal_le_ofReal h))
    rw [ENNReal.ofReal_natCast,ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,ENNReal.ofReal_coe_nnreal]
    exact hcard
  have hd : ∀ i ∈ S, dist z (v i) < (T : ℝ) := by
    intro i hi
    obtain ⟨y,hy,he⟩ := hz i hi
    change v i + y = z at he
    rw [← he,dist_eq_norm,add_sub_cancel_left]
    exact cube_norm hy
  apply spans_exact S v z ht' _ hd hc
  · intro i hi j hj
    obtain ⟨x,hx⟩ := lattice_difference i j
    apply Submodule.subset_span
    refine ⟨x,hx,?_⟩
    rw [← dist_eq_norm]
    have hh := dist_triangle (v i) z (v j)
    rw [dist_comm (v i) z] at hh
    linarith [hd i hi,hd j hj]
  intro i _ j _ hn
  obtain ⟨x,hx⟩ := lattice_difference i j
  rw [dist_eq_norm,show v i - v j = _ from hx.symm]
  apply separated
  intro he
  apply hn
  apply Subtype.ext
  apply sub_eq_zero.mp
  simpa [he] using hx.symm

theorem small_basis_exact (B : ℕ) (hB : 1 ≤ B) : Conjugate.SmallBasis B := by
  have hp : (1 : ℝ) ≤ B := by exact_mod_cast hB
  refine ⟨(B : ℝ) * (5 + 7 * B),one_le_mul_of_one_le_of_one_le hp (by linarith),?_⟩
  intro K fld num h
  obtain ⟨b,hb⟩ := extract (bounded_span_exact (size_ge K B) (size_bound h))
  refine ⟨b,fun i => ?_⟩
  have ht : (1 : ℝ) ≤ 2 * (size B K : ℝ) :=
    one_le_mul_of_one_le_of_one_le one_le_two (by exact_mod_cast size_ge K B)
  have hi := Conjugate.integer_height (K := K) ⟨b i,(hb i).1⟩ ht (hb i).2
  rw [mul_assoc]
  exact hi.trans (mul_le_mul (Nat.cast_le.mpr h) (size_log h)
    (Real.log_nonneg ht) (Nat.cast_nonneg _))

end RPH.BasisVolume
