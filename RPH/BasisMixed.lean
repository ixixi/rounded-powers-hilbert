module

public import RPH.BasisPacking
public import RPH.BasisCube

@[expose] public section


/-! The mixed real embedding, with complex coordinates retained once. -/
noncomputable section
open MeasureTheory Module NumberField NumberField.mixedEmbedding Set Metric
open scoped Classical Pointwise NNReal ENNReal
namespace RPH.BasisVolume
variable {K : Type} [Field K] [NumberField K]

theorem separated {u : 𝓞 K} (h : u ≠ 0) : 1 ≤ ‖mixedEmbedding K (u : K)‖ := by
  by_contra! hb
  let w : InfinitePlace K := Classical.ofNonempty
  have hv (v : InfinitePlace K) : v u < 1 := by
    rw [← normAtPlace_apply]
    refine lt_of_le_of_lt ?_ hb
    rw [norm_eq_sup'_normAtPlace]
    exact Finset.le_sup' (fun w : InfinitePlace K => normAtPlace w (mixedEmbedding K (u : K))) (Finset.mem_univ v)
  exact (hv w).not_ge (InfinitePlace.one_le_of_lt_one h (fun z _ => hv z))

omit [NumberField K] in
theorem lattice_difference (a b : mixedEmbedding.integerLattice K) :
    ∃ x : 𝓞 K, mixedEmbedding K (x : K) = a.val - b.val := by
  exact (a-b).property

theorem bounded_span {T : ℝ≥0} (ht : 1 ≤ T)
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
  apply spans S v z ht' _ hd hc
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

end RPH.BasisVolume
