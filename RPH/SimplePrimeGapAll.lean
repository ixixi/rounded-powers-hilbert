module

public import RPH.SimplePrimeGapMerge
public import RPH.SimplePrimeGapIntrinsic
public import RPH.GapOffMultiples

@[expose] public section


/-! The gap at every time below the rank threshold. -/
noncomputable section
open NumberField Filter RPH.Applications RPH.VojtaUse
open scoped Classical
namespace RPH.SimplePrime.Gap
variable {K : Type} [Field K] [NumberField K] {X : ℝ} {x : K} {h : ℕ}

theorem finite_threshold (hs : OAI.NumberTheory.Vojta.Setup) (ht : Truncated)
    (hr : LogForm.RegularFactorial) (hx : 1 < X) (ha : IsAlgebraic ℚ X)
    (hm : Coeff.First X h) (hrank : 2 < Main.threshold_rank (X^h))
    [IsGalois ℚ K] (s : K →ₐ[ℚ] ℂ) (he : s x = ((X^h : ℝ) : ℂ)) :
    FiniteFormula s x X h :=
  from_two_ranges s he hx hm.1.1 hm.1.2 hrank
    (powers hs ht hr s he hm.1.2 hrank) (off_multiples hs ht hr hx ha hm hrank)

theorem finite_exists (hs : OAI.NumberTheory.Vojta.Setup) (ht : Truncated)
    (hr : LogForm.RegularFactorial) (hx : 1 < X) (ha : IsAlgebraic ℚ X)
    (hm : Coeff.First X h) (hrank : 2 < Main.threshold_rank (X^h)) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L)
      (s : L →ₐ[ℚ] ℂ) (y : L), s y = ((X^h : ℝ) : ℂ) ∧ FiniteFormula s y X h := by
  have hb := one_lt_pow₀ hx hm.1.1.ne'
  obtain ⟨L,_,_,f,y,he,_⟩ := Frame.exists_consecutive hb (ha.pow h) 2
  let _ := f.galois
  exact ⟨L,inferInstance,inferInstance,f.galois,f.incl,y,he,
    finite_threshold hs ht hr hx ha hm hrank f.incl he⟩

theorem below (hs : OAI.NumberTheory.Vojta.Setup) (ht : Truncated)
    (hr : LogForm.RegularFactorial) (hx : 1 < X) (ha : IsAlgebraic ℚ X)
    (hb : Main.below X 2) :
    ∀ᶠ n in atTop, 0 < gap X n ∧
      (∃ p : ℕ, p.Prime ∧ (gap X n).natAbs.factorization p = 1) ∧
      ∀ y : ℤ, ∀ d : ℕ, 2 ≤ d → gap X n ≠ y ^ d := by
  by_cases hi : Disc.InfiniteThreshold X
  · obtain ⟨hp,_,_,_,_,hq⟩ := gap_infinite hs ht hr hx ha hi
    exact (hp.and hq).mono fun _ h => ⟨h.1,h.2,not_power_of_simple h.2⟩
  have hex : ∃ m : ℕ, 0 < m ∧ (Main.Pisot (X^m) ∨ Main.Salem (X^m)) :=
    by_contradiction fun hn => hi fun n h h' => hn ⟨n,h,h'⟩
  have hm : Coeff.First X (Nat.find hex) :=
    ⟨Nat.find_spec hex,fun _ h => Nat.find_min' hex h⟩
  obtain ⟨L,_,_,_,s,y,_,_,_,_,hp,hq,hr⟩ := finite_exists hs ht hr hx ha hm (hb _ hm)
  exact hp.and (hq.and hr)

end RPH.SimplePrime.Gap
