module

public import RPH.TraceReduction

@[expose] public section


/-! A quantitative small power basis.  Minkowski's asymmetric body gives
a primitive integer with all archimedean conjugates bounded. -/
noncomputable section
open NumberField NumberField.InfinitePlace Height IntermediateField
open scoped Classical NNReal ENNReal
namespace RPH.Conjugate
variable {B : ℕ} {K : Type} [Field K] [NumberField K]

def radius (B : ℕ) (K : Type) [Field K] [NumberField K] : ℝ≥0 :=
  NNReal.sqrt ‖discr K‖₊ * 2^B + 1

open NumberField.mixedEmbedding in
theorem minkowski_radius (h : Module.finrank ℚ K ≤ B) :
    minkowskiBound K ↑1 < (radius B K : ℝ≥0∞) := by
  unfold radius
  refine lt_of_le_of_lt ?_ (ENNReal.coe_lt_coe.mpr (lt_add_one _))
  rw [minkowskiBound,volume_fundamentalDomain_fractionalIdealLatticeBasis,Units.val_one,
    FractionalIdeal.absNorm_one,Rat.cast_one,ENNReal.ofReal_one,one_mul,
    mixedEmbedding.finrank,volume_fundamentalDomain_latticeBasis,ENNReal.coe_mul,
    ENNReal.coe_pow,ENNReal.coe_ofNat]
  conv_rhs =>
    lhs
    rw [← one_mul (↑(NNReal.sqrt ‖discr K‖₊) : ℝ≥0∞)]
  gcongr
  · exact pow_le_one₀ (by positivity) (by simp)
  · exact one_le_two

open NumberField.mixedEmbedding in
theorem generator (h : Module.finrank ℚ K ≤ B) :
    ∃ a : 𝓞 K, ℚ⟮(a : K)⟯ = ⊤ ∧ ∀ w : InfinitePlace K, w a ≤ (radius B K : ℝ) + 1 := by
  let w : InfinitePlace K := Classical.ofNonempty
  have hR : 0 ≤ (radius B K : ℝ) := by positivity
  rcases w.isReal_or_isComplex with hw | hw
  · obtain ⟨a,ha,hv⟩ := exists_primitive_element_lt_of_isReal K hw
      (lt_of_lt_of_le (minkowski_radius h)
        (le_mul_of_one_le_left (by positivity) (by exact_mod_cast one_le_convexBodyLTFactor K)))
    refine ⟨a,ha,fun v => (hv v).le.trans ?_⟩
    rw [NNReal.coe_max,NNReal.coe_one]
    exact max_le (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_left hR)
  · obtain ⟨a,ha,hv⟩ := exists_primitive_element_lt_of_isComplex K hw
      (lt_of_lt_of_le (minkowski_radius h)
        (le_mul_of_one_le_left (by positivity) (by exact_mod_cast one_le_convexBodyLT'Factor K)))
    refine ⟨a,ha,fun v => (hv v).le.trans ?_⟩
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith⟩

theorem integer_height (a : 𝓞 K) {u : ℝ} (hu : 1 ≤ u)
    (h : ∀ v : InfinitePlace K, v a ≤ u) :
    logHeight₁ (a : K) ≤ Module.finrank ℚ K * Real.log u := by
  have hf (v : FinitePlace K) : Real.posLog (v (a : K)) = 0 := by
    rw [Real.posLog_eq_zero_iff,abs_of_nonneg (show 0 ≤ v (a : K) from v.val.nonneg _)]
    exact FinitePlace.norm_embedding_eq v a ▸ FinitePlace.norm_le_one K v.maximalIdeal a
  rw [NumberField.logHeight₁_eq]
  simp only [hf,finsum_zero,add_zero]
  rw [← InfinitePlace.sum_mult_eq,Nat.cast_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Real.posLog_eq_log_max_one (show 0 ≤ v (a : K) from v.val.nonneg _)]
  exact Real.log_le_log (by positivity) (max_le hu (h v))

theorem radius_log (h : Module.finrank ℚ K ≤ B) :
    Real.log ((radius B K : ℝ) + 1) ≤ (3 + 2 * B) * (logDisc K + 1) := by
  let d := |(discr K : ℝ)|
  have hd : 1 ≤ d := by
    unfold d
    exact_mod_cast (show (1 : ℤ) ≤ |discr K| from Int.add_one_le_of_lt
      (abs_pos.mpr (discr_ne_zero K)))
  have hp : 0 < d := by linarith
  have ht : (1 : ℝ) ≤ 2^B := one_le_pow₀ (by norm_num)
  have he : (radius B K : ℝ) + 1 ≤ 3 * d * 2^B := by
    have hs : (NNReal.sqrt ‖discr K‖₊ : ℝ) ≤ d := by
      rw [Real.coe_sqrt,coe_nnnorm,Int.norm_eq_abs]
      exact Real.sqrt_le_iff.mpr ⟨hp.le,by change d ≤ d^2; nlinarith⟩
    rw [radius,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_ofNat,NNReal.coe_one]
    nlinarith [mul_le_mul_of_nonneg_right hs (by positivity : (0 : ℝ) ≤ 2^B)]
  have he' : Real.log d = (Module.finrank ℚ K : ℝ) * logDisc K :=
    (mul_div_cancel₀ _ (show (Module.finrank ℚ K : ℝ) ≠ 0 from
      (Nat.cast_pos.mpr Module.finrank_pos).ne')).symm
  apply (Real.log_le_log (by positivity) he).trans
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_mul (by norm_num) hp.ne',he']
  have hn := logDisc_nonneg K
  have hh : (Module.finrank ℚ K : ℝ) ≤ B := Nat.cast_le.mpr h
  nlinarith [Real.log_le_self (by norm_num : (0 : ℝ) ≤ 3),
    Real.log_le_self (by norm_num : (0 : ℝ) ≤ 2),Nat.cast_nonneg (α := ℝ) B]

theorem small_basis (B : ℕ) (hB : 1 ≤ B) : SmallBasis B := by
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  refine ⟨(B : ℝ) * (B * (3 + 2 * B)),one_le_mul_of_one_le_of_one_le hB'
    (one_le_mul_of_one_le_of_one_le hB' (by linarith)),?_⟩
  intro K fld num h
  obtain ⟨a,ha,hv⟩ := generator h
  let P := PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral (R := ℚ) (a : K)) ha
  refine ⟨P.basis.reindex (finCongr P.finrank.symm),fun i => ?_⟩
  rw [Module.Basis.reindex_apply,PowerBasis.basis_eq_pow,logHeight₁_pow]
  have ht : P.gen = (a : K) := PowerBasis.ofAdjoinSimpleEqTop_gen _ _
  rw [ht,mul_assoc,mul_assoc]
  have hd : (Module.finrank ℚ K : ℝ) ≤ B := Nat.cast_le.mpr h
  have hl := integer_height a (le_add_of_nonneg_left (by positivity)) hv
  have hp : 0 ≤ logHeight₁ (a : K) := Real.log_nonneg (one_le_mulHeight₁ _)
  refine mul_le_mul (show (((finCongr P.finrank.symm).symm i).val : ℝ) ≤ B from
    Nat.cast_le.mpr (i.isLt.le.trans h)) (hl.trans ?_) hp (by positivity)
  exact mul_le_mul hd (radius_log h)
    (Real.log_nonneg (le_add_of_nonneg_left (by positivity))) (by positivity)

end RPH.Conjugate
