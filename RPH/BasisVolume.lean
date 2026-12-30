module

public import RPH.BasisMixed
public import RPH.TraceEstimate

@[expose] public section


/-! A small integral basis over the rationals, by averaging and packing. -/
noncomputable section
open MeasureTheory Module NumberField NumberField.mixedEmbedding Set Metric
open scoped Classical Pointwise NNReal ENNReal
namespace RPH.BasisVolume
variable {K : Type} [Field K] [NumberField K] {B : ℕ}

theorem extract {T : ℝ≥0}
    (hs : Submodule.span ℝ {x : mixedSpace K | ∃ a : 𝓞 K,
      mixedEmbedding K (a : K) = x ∧ ‖x‖ ≤ 2 * (T : ℝ)} = ⊤) :
    ∃ b : Basis (Fin (Module.finrank ℚ K)) ℚ K, ∀ i,
      IsIntegral ℤ (b i) ∧ ∀ w : InfinitePlace K, w (b i) ≤ 2 * (T : ℝ) := by
  obtain ⟨s,hs',he,hi⟩ := exists_linearIndependent ℝ
    {x : mixedSpace K | ∃ a : 𝓞 K,
      mixedEmbedding K (a : K) = x ∧ ‖x‖ ≤ 2 * (T : ℝ)}
  rw [hs] at he
  have : Finite s := hi.finite
  let _ := Fintype.ofFinite s
  let b := Basis.mk hi (by rw [Subtype.range_coe,he])
  have hcard : Fintype.card s = Module.finrank ℚ K := by
    rw [← Module.finrank_eq_card_basis b,mixedEmbedding.finrank]
  choose a ha hb using (fun i : s => hs' i.property)
  let v (i : s) := (a i : K)
  let φ := (mixedEmbedding K).toRatAlgHom.toLinearMap
  have hq : LinearIndependent ℚ v := by
    apply LinearIndependent.of_comp φ
    rw [show φ ∘ v = (Subtype.val : s → mixedSpace K) from funext ha]
    exact hi.restrict_scalars (by simp; exact Rat.cast_injective)
  have : Nonempty s := Fintype.card_pos_iff.mp (hcard.symm ▸ Module.finrank_pos)
  let b' := basisOfLinearIndependentOfCardEqFinrank hq hcard
  let e : s ≃ Fin (Module.finrank ℚ K) := (Fintype.equivFin s).trans (finCongr hcard)
  refine ⟨b'.reindex e,fun i => ?_⟩
  rw [Basis.reindex_apply]
  unfold b'
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  refine ⟨(a _).property,fun w => ?_⟩
  apply le_trans _ (hb (e.symm i))
  rw [← normAtPlace_apply,show mixedEmbedding K (v (e.symm i)) = _ from ha _,
    norm_eq_sup'_normAtPlace]
  exact Finset.le_sup' (fun t : InfinitePlace K => normAtPlace t (e.symm i).val) (Finset.mem_univ w)

def size (B : ℕ) (K : Type) [Field K] [NumberField K] : ℝ≥0 :=
  5^B * ((2⁻¹ : ℝ≥0)^InfinitePlace.nrComplexPlaces K * NNReal.sqrt ‖discr K‖₊ + 1)

theorem size_ge (K : Type) [Field K] [NumberField K] (B : ℕ) : 1 ≤ size B K :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by simp)

theorem size_bound (h : Module.finrank ℚ K ≤ B) :
    5^(Module.finrank ℚ K - 1) * volume (ZSpan.fundamentalDomain (latticeBasis K)) <
      (size B K : ℝ≥0∞) := by
  rw [volume_fundamentalDomain_latticeBasis,size,ENNReal.coe_mul,ENNReal.coe_pow,
    ENNReal.coe_ofNat,ENNReal.coe_add,ENNReal.coe_one]
  rw [ENNReal.coe_mul,ENNReal.coe_pow,ENNReal.coe_inv (by norm_num),ENNReal.coe_ofNat]
  apply lt_of_le_of_lt (mul_le_mul' (pow_le_pow_right₀ (by norm_num : 1 ≤ (5 : ℝ≥0∞))
    (by omega : Module.finrank ℚ K - 1 ≤ B)) (le_refl _))
  apply (ENNReal.mul_lt_mul_iff_right (pow_ne_zero _ (by norm_num : (5 : ℝ≥0∞) ≠ 0))
    (by finiteness)).mpr
  exact ENNReal.lt_add_right (by finiteness) one_ne_zero

theorem small_conjugates (h : Module.finrank ℚ K ≤ B) :
    ∃ b : Basis (Fin (Module.finrank ℚ K)) ℚ K, ∀ i,
      IsIntegral ℤ (b i) ∧ ∀ w : InfinitePlace K, w (b i) ≤ 2 * (size B K : ℝ) :=
  extract (bounded_span (size_ge K B) (size_bound h))

theorem size_log (h : Module.finrank ℚ K ≤ B) :
    Real.log (2 * (size B K : ℝ)) ≤ (5 + 7 * B) * (logDisc K + 1) := by
  have ht : size B K ≤ 5^B * (Conjugate.radius B K + 1) := by
    unfold size Conjugate.radius
    gcongr
    apply le_trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) (by simp)))
    exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num : (1 : ℝ≥0) ≤ 2)
      (n := B))).trans (le_add_of_nonneg_right zero_le_one)
  have hh : 1 ≤ (size B K : ℝ) := by exact_mod_cast size_ge K B
  apply le_trans (Real.log_le_log (by linarith) (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) zero_le_two))
  rw [NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_ofNat,NNReal.coe_add,NNReal.coe_one,
    Real.log_mul (by norm_num) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow]
  have hb := Nat.cast_nonneg (α := ℝ) B
  nlinarith [Real.log_le_self (by norm_num : (0 : ℝ) ≤ 2),
    Real.log_le_self (by norm_num : (0 : ℝ) ≤ 5),Conjugate.radius_log h,logDisc_nonneg K]

theorem small_basis (B : ℕ) (hB : 1 ≤ B) : Conjugate.SmallBasis B := by
  have hp : (1 : ℝ) ≤ B := by exact_mod_cast hB
  refine ⟨(B : ℝ) * (5 + 7 * B),one_le_mul_of_one_le_of_one_le hp (by linarith),?_⟩
  intro K fld num h
  obtain ⟨b,hb⟩ := small_conjugates h
  refine ⟨b,fun i => ?_⟩
  have ht : (1 : ℝ) ≤ 2 * (size B K : ℝ) :=
    one_le_mul_of_one_le_of_one_le one_le_two (by exact_mod_cast size_ge K B)
  have hi := Conjugate.integer_height (K := K) ⟨b i,(hb i).1⟩ ht (hb i).2
  rw [mul_assoc]
  exact hi.trans (mul_le_mul (Nat.cast_le.mpr h) (size_log h)
    (Real.log_nonneg ht) (Nat.cast_nonneg _))

theorem reduction {k : ℕ} {a : Fin k → ℝ} (h : Conjugate.RationalRoots a) :
    RootExclusion a :=
  Conjugate.root_exclusion h small_basis (fun B D _ _ => Trace.product_size k B D)

end RPH.BasisVolume
