module

public import RPH.SimplePrimeRad
public import RPH.ModelHeightLocal
public import Mathlib.NumberTheory.NumberField.ProductFormula

@[expose] public section


/-! Pull a finite set of rational primes up to every finite place
of an arbitrary number field, and compute the untruncated total. -/
noncomputable section
open scoped Classical
open NumberField Finset RPH.ModelHeight
namespace RPH.SimplePrime

variable {K : Type} [Field K] [NumberField K]

def above (K : Type) [Field K] [NumberField K] (T : Finset ℕ) : Finset (FinitePlace K) :=
  T.biUnion fun p => if hp : Nat.Prime p then
    (FinitePlace.hasFiniteMulSupport (show (p : K) ≠ 0 from Nat.cast_ne_zero.mpr hp.ne_zero)).toFinset
    else ∅

theorem mem_above {v : FinitePlace K} {T : Finset ℕ} :
    v ∈ above K T ↔ ∃ p ∈ T, Nat.Prime p ∧ v (p : K) ≠ 1 := by
  rw [above,mem_biUnion]
  refine exists_congr fun p => and_congr_right fun _ => ?_
  by_cases hp : Nat.Prime p
  · simp [hp,Function.mulSupport]
  · simp [hp]

theorem place_nat_one (v : FinitePlace K) (p : ℕ) :
    v (p : K) = 1 ↔ (p : 𝓞 K) ∉ v.maximalIdeal.asIdeal := by
  have h := FinitePlace.norm_eq_one_iff_notMem K v.maximalIdeal (p : 𝓞 K)
  rw [map_natCast,FinitePlace.norm_embedding_eq] at h
  exact h

theorem unit_at_other (v : FinitePlace K) {p q : ℕ} (hpq : p.Coprime q)
    (hv : v (p : K) ≠ 1) : v (q : K) = 1 := by
  rw [ne_eq,place_nat_one] at hv
  rw [place_nat_one]
  have hp := not_not.mp hv
  intro hq
  have hc : IsCoprime (p : 𝓞 K) (q : 𝓞 K) := by
    simpa only [map_natCast] using hpq.isCoprime.map (algebraMap ℤ (𝓞 K))
  obtain ⟨x,y,hxy⟩ := hc
  apply v.maximalIdeal.isPrime.ne_top
  rw [Ideal.eq_top_iff_one,← hxy]
  exact v.maximalIdeal.asIdeal.add_mem (v.maximalIdeal.asIdeal.mul_mem_left x hp)
    (v.maximalIdeal.asIdeal.mul_mem_left y hq)

theorem sum_neg_log_nat (K : Type) [Field K] [NumberField K] (a : ℕ) (ha : a ≠ 0) :
    (∑ᶠ v : FinitePlace K, -Real.log (v (a : K))) =
      (Module.finrank ℚ K : ℝ) * Real.log a := by
  have h : (a : K) ≠ 0 := Nat.cast_ne_zero.mpr ha
  rw [finsum_neg_distrib,← Real.log_finprod (f := fun v : FinitePlace K => v (a : K)) (fun v => v.val.pos h),
    FinitePlace.prod_eq_inv_abs_norm h,Algebra.norm_natCast]
  simp only [Rat.cast_inv,Rat.cast_abs,Rat.cast_pow,Rat.cast_natCast,
    Real.log_abs,Real.log_inv,neg_neg,Real.log_pow]

def remaining (T : Finset ℕ) (b : ℤ) : ℕ :=
  ∏ p ∈ b.natAbs.primeFactors \ T, p ^ b.natAbs.factorization p

theorem remaining_pos (T : Finset ℕ) (b : ℤ) : 0 < remaining T b :=
  prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1).pos _

theorem log_remaining (T : Finset ℕ) (b : ℤ) :
    Real.log (remaining T b) = untruncated T b := by
  have hn : ∀ p ∈ b.natAbs.primeFactors \ T, (p : ℝ) ^ b.natAbs.factorization p ≠ 0 :=
    fun _ hp => pow_ne_zero _ (Nat.cast_ne_zero.mpr
      (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1).ne_zero)
  simp only [remaining,untruncated,Nat.cast_prod,Nat.cast_pow,Real.log_prod hn,Real.log_pow]

theorem place_remaining_in {T : Finset ℕ} {v : FinitePlace K}
    (hv : v ∈ above K T) (b : ℤ) : v (remaining T b : K) = 1 := by
  obtain ⟨p,hp,hp',hv⟩ := mem_above.mp hv
  change v.val _ = _
  simp only [remaining,Nat.cast_prod,Nat.cast_pow,map_prod,map_pow]
  apply prod_eq_one
  intro q hq
  obtain ⟨hq,hqt⟩ := mem_sdiff.mp hq
  have hc := (Nat.coprime_primes hp' (Nat.prime_of_mem_primeFactors hq)).mpr
    (show p ≠ q by rintro rfl; contradiction)
  rw [show v.val (q : K) = 1 from unit_at_other v hc hv,one_pow]

theorem place_remaining_out {T : Finset ℕ} {v : FinitePlace K}
    (hv : v ∉ above K T) (b : ℤ) (hb : b ≠ 0) : v (remaining T b : K) = v (b : K) := by
  have hv' : v.val (b.natAbs : K) = v.val (b : K) := by
    rw [← Int.cast_natCast,Int.natCast_natAbs]
    rcases le_total 0 b with he|he
    · rw [abs_of_nonneg he]
    · rw [abs_of_nonpos he,Int.cast_neg,map_neg_eq_map]
  change v.val _ = v.val _
  rw [← hv']
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization (Int.natAbs_ne_zero.mpr hb)]
  simp only [remaining,Nat.cast_prod,Nat.cast_pow,map_prod,map_pow]
  apply prod_subset sdiff_subset
  intro p hp hpt
  have ht : p ∈ T := by_contradiction fun h => hpt (mem_sdiff.mpr ⟨hp,h⟩)
  have hu : v.val (p : K) = 1 := by_contradiction fun h =>
    hv (mem_above.mpr ⟨p,ht,Nat.prime_of_mem_primeFactors hp,h⟩)
  rw [hu,one_pow]


theorem finite_log_support {a : K} (ha : a ≠ 0) :
    Function.HasFiniteSupport (fun v : FinitePlace K => -Real.log (v a)) := by
  apply (FinitePlace.hasFiniteMulSupport ha).subset
  intro v hv h
  exact hv (by simp only [h,Real.log_one,neg_zero])

theorem away_log_eq (S : Finset (FinitePlace K)) {a : K} (ha : a ≠ 0) :
    away S (fun v => -Real.log (v a)) =
      ∑ᶠ v : FinitePlace K, if v ∈ S then 0 else -Real.log (v a) := by
  have hf := finite_log_support ha
  let U := S ∪ hf.toFinset
  have hs : S ⊆ U := subset_union_left
  have hu : Function.support (fun v : FinitePlace K => -Real.log (v a)) ⊆ U :=
    fun v hv => mem_union_right _ (hf.mem_toFinset.mpr hv)
  rw [away_sum hs hu,finsum_eq_sum_of_support_subset _ (s := U \ S)]
  · exact sum_congr rfl (fun v hv => (ite_eq_right (mem_sdiff.mp hv).2).symm)
  intro v hv
  have hn : v ∉ S := fun h => hv (ite_eq_left h)
  exact mem_sdiff.mpr ⟨hu (fun h => hv ((ite_eq_right hn).trans h)),hn⟩

theorem away_untruncated (K : Type) [Field K] [NumberField K]
    (T : Finset ℕ) (b : ℤ) (hb : b ≠ 0) :
    away (above K T) (fun v => -Real.log (v (b : K))) / Module.finrank ℚ K =
      untruncated T b := by
  rw [away_log_eq _ (Int.cast_ne_zero.mpr hb)]
  have he (v : FinitePlace K) :
      (if v ∈ above K T then 0 else -Real.log (v (b : K))) =
        -Real.log (v (remaining T b : K)) := by
    split
    · rename_i h; rw [place_remaining_in h,Real.log_one,neg_zero]
    · rename_i h; rw [place_remaining_out h b hb]
  have hn : (Module.finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  simp_rw [he]
  rw [sum_neg_log_nat K _ (remaining_pos T b).ne',log_remaining,mul_div_cancel_left₀ _ hn]

end RPH.SimplePrime
