module

public import RPH.SimplePrimeRad
public import Mathlib.NumberTheory.NumberField.ProductFormula
public import OAI.NumberTheory.Vojta.Statements

@[expose] public section


/-! A truncated count of prime ideals above divisors of a nonzero
integer is bounded by the logarithm of its radical, with absolute
degree normalization. No unramifiedness condition is needed. -/
noncomputable section
open scoped Classical
open NumberField IsDedekindDomain CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
namespace RPH.SimplePrime
variable {F : Type} [Field F] [NumberField F]

theorem rad_mem (w : Primes F) {b : ℤ} (hb : b ≠ 0)
    (h : (b : 𝓞 F) ∈ w.asIdeal) : (rad b : 𝓞 F) ∈ w.asIdeal := by
  have ha : (b.natAbs : 𝓞 F) ∈ w.asIdeal := by
    rw [← Int.cast_natCast,Int.natCast_natAbs]
    rcases le_total 0 b with hb'|hb'
    · rwa [abs_of_nonneg hb']
    · rw [abs_of_nonpos hb',Int.cast_neg]
      exact w.asIdeal.neg_mem h
  have hprod : (∏ p ∈ b.natAbs.primeFactors, (p : 𝓞 F) ^ b.natAbs.factorization p) ∈ w.asIdeal := by
    simpa only [Nat.cast_prod,Nat.cast_pow] using
      (show ((∏ p ∈ b.natAbs.primeFactors, p ^ b.natAbs.factorization p : ℕ) : 𝓞 F) ∈ w.asIdeal by
        rwa [← Nat.prod_primeFactors_pow_factorization (Int.natAbs_ne_zero.mpr hb)])
  obtain ⟨p,hp,hd⟩ := Ideal.IsPrime.prod_mem_iff.mp hprod
  rw [rad,Nat.cast_prod]
  exact Ideal.IsPrime.prod_mem_iff.mpr ⟨p,hp,w.isPrime.mem_of_pow_mem _ hd⟩

theorem norm_sum_bound (s : Finset (Primes F)) (r : ℕ) (hr : 0 < r)
    (h : ∀ w ∈ s, (r : 𝓞 F) ∈ w.asIdeal) :
    (∑ w ∈ s, logAbsoluteNorm w) ≤ Real.log r * Module.finrank ℚ F := by
  have hi : Ideal.span {(r : 𝓞 F)} ≤ ∏ w ∈ s, w.asIdeal := by
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime]
    · exact le_iInf₂ fun w hw => (Ideal.span_singleton_le_iff_mem _).mpr (h w hw)
    intro v _ w _ hvw
    exact Ideal.isCoprime_of_isMaximal (fun he => hvw (HeightOneSpectrum.ext he))
  have hd := Ideal.absNorm_dvd_absNorm_of_le hi
  rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank,map_prod] at hd
  have hn (w : Primes F) : 0 < (w.asIdeal.absNorm : ℝ) := by
    exact_mod_cast zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm w)
  have hle : (∏ w ∈ s, (w.asIdeal.absNorm : ℝ)) ≤ (r : ℝ)^Module.finrank ℚ F := by
    exact_mod_cast Nat.le_of_dvd (pow_pos hr _) hd
  have hlog := Real.log_le_log (Finset.prod_pos fun w _ => hn w) hle
  rw [Real.log_prod (fun w _ => (hn w).ne'),Real.log_pow,mul_comm] at hlog
  exact hlog

theorem truncated_le_lograd (P : Primes F → Prop) [DecidablePred P]
    (b : ℤ) (hb : b ≠ 0) (h : ∀ w, P w → (b : 𝓞 F) ∈ w.asIdeal) :
    (∑ᶠ w, if P w then logAbsoluteNorm w else 0) / Module.finrank ℚ F ≤ lograd b := by
  have hf : {w | P w}.Finite := by
    have hne : Ideal.span {(b : 𝓞 F)} ≠ 0 := by simp [hb]
    exact (Ideal.finite_factors hne).subset (fun w hw => Ideal.dvd_span_singleton.mpr (h w hw))
  have hp : 0 < (Module.finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos
  apply (div_le_iff₀ hp).mpr
  rw [finsum_eq_sum_of_support_subset _ (s := hf.toFinset)]
  · refine le_trans (le_of_eq (Finset.sum_congr rfl ?_))
      (norm_sum_bound hf.toFinset (rad b) (rad_pos b) ?_)
    · intro w hw
      exact ite_eq_left (show P w from hf.mem_toFinset.mp hw)
    · intro w hw
      exact rad_mem w hb (h w (hf.mem_toFinset.mp hw))
  · intro w hw
    exact hf.mem_toFinset.mpr (by_contradiction fun hh => hw (ite_eq_right hh))

variable {k : Type} [Field k] [NumberField k] [Algebra k F] {X : Scheme.{0}} {π : X ⟶ sp k}

theorem count_le_lograd (M : CountingModel π) (D : Set X) (x : Pt π F)
    (b : ℤ) (hb : b ≠ 0)
    (h : ∀ w : Primes F, Hit M D x w → (b : 𝓞 F) ∈ w.asIdeal) :
    count M D x ≤ lograd b :=
  truncated_le_lograd (Hit M D x) b hb h

end RPH.SimplePrime
