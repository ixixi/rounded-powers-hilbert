module

public import RPH.GapOffClasses
public import RPH.GapResidue
public import RPH.SimplePrimeBound

@[expose] public section


/-! The prime sums off the multiples of the exceptional exponent. -/
noncomputable section
open Filter RPH.Applications RPH.VojtaUse
open scoped Classical
namespace RPH.SimplePrime.Gap
variable {X : ℝ} {h : ℕ}

theorem off_estimates (hs : OAI.NumberTheory.Vojta.Setup) (ht : Truncated)
    (hr : LogForm.RegularFactorial) (hx : 1 < X) (ha : IsAlgebraic ℚ X)
    (hm : Coeff.First X h) (hrank : 2 < Main.threshold_rank (X^h)) :
    (∀ᶠ m in atTop, ¬ h ∣ m → gap X m ≠ 0) ∧
    Sublinear id (fun m => if h ∣ m then 0 else logR1 (gap X m) - m * Real.log X) ∧
    Sublinear id (fun m => if h ∣ m then 0 else logsf (gap X m) - m * Real.log X) ∧
    Sublinear id (fun m => if h ∣ m then 0 else lograd (gap X m) - m * Real.log X) := by
  obtain ⟨K,_,_,f,x,he,hd,hpos⟩ := off_frame hx ha hm
  have H := prime_bound f.localFrame hs ht hr
  have hall (c : ℕ) (hc : c < f.M) (hn : ¬ h ∣ c) :
      let b n := gap X (f.M*n+c)
      (∀ᶠ n in atTop, b n ≠ 0) ∧
      Sublinear id (fun n => logR1 (b n) - ((f.M*n+c : ℕ) : ℝ) * Real.log X) ∧
      Sublinear id (fun n => logsf (b n) - ((f.M*n+c : ℕ) : ℝ) * Real.log X) ∧
      Sublinear id (fun n => lograd (b n) - ((f.M*n+c : ℕ) : ℝ) * Real.log X) := by
    rcases off_classes f he hx hm hd hrank hn with hw | ⟨P,hP,hi,hrob⟩
    · exact residue_full f H hx hpos hc hw
    · exact residue_half f H hx hpos hc P hP hi hrob
  exact ⟨eventually_off f.pos hd (fun c hc hn => (hall c hc hn).1),
    sublinear_off f.pos hd (fun c hc hn => (hall c hc hn).2.1),
    sublinear_off f.pos hd (fun c hc hn => (hall c hc hn).2.2.1),
    sublinear_off f.pos hd (fun c hc hn => (hall c hc hn).2.2.2)⟩

theorem off_multiples (hs : OAI.NumberTheory.Vojta.Setup) (ht : Truncated)
    (hr : LogForm.RegularFactorial) (hx : 1 < X) (ha : IsAlgebraic ℚ X)
    (hm : Coeff.First X h) (hrank : 2 < Main.threshold_rank (X^h)) :
    Sublinear id (fun m => if h ∣ m then 0 else logR1 (gap X m) - m * Real.log X) ∧
    Sublinear id (fun m => if h ∣ m then 0 else logsf (gap X m) - m * Real.log X) ∧
    Sublinear id (fun m => if h ∣ m then 0 else lograd (gap X m) - m * Real.log X) :=
  (off_estimates hs ht hr hx ha hm hrank).2

end RPH.SimplePrime.Gap
