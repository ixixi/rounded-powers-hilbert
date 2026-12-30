module

public import RPH.DiscApplication
public import RPH.SimplePrimeFull

@[expose] public section


/-! Discriminants of the rounded polynomial and of any of its root fields. -/

noncomputable section
open Filter RPH.Groups RPH.SimplePrime RPH.Main RPH.Series RPH.VojtaUse
namespace RPH.Disc

variable {d : ℕ} {x : ℝ} {c : Fin d → ℤ} {v : ℕ → Fin d → ℤ}

theorem fixed_infinite (hs : OAI.NumberTheory.Vojta.Setup) (ht : Truncated)
    (hr : LogForm.RegularFactorial) (hd : 0 < d) (hx : 1 < x)
    (ha : IsAlgebraic ℚ x) (hi : InfiniteThreshold x)
    (G : MvPolynomial (Fin d) ℤ)
    (hG : ∀ (K : Type) [Field K] [NumberField K], Squarefree (MvPolynomial.map (algebraMap ℤ K) G)) :
    let b n := MvPolynomial.eval (floorSeq (consecutive x d) n) G
    (∀ᶠ n in atTop, b n ≠ 0) ∧
    Sublinear id (fun n => logR1 (b n) - Real.log |(b n:ℝ)|) ∧
    Sublinear id (fun n => logsf (b n) - Real.log |(b n:ℝ)|) ∧
    Sublinear id (fun n => lograd (b n) - Real.log |(b n:ℝ)|) := by
  obtain ⟨K,_,_,f,hpos,_,hw⟩ := full hd hx ha hi
  have hz : Sublinear id (fun m => logErrorAt (fun n i => consecutive x d i ^ n) m
      (floorSeq (consecutive x d) m)) := by
    change Sublinear id (fun m => logError (consecutive x d) m (floorSeq (consecutive x d) m))
    simp only [Sublinear,logError_floor,zero_div]
    exact tendsto_const_nhds
  exact fixed_full f.localFrame hs ht hr hpos (fun n _ => hw n) hz G (hG K)

variable (hp : BranchPurity) (hcomp : Splitting.Comparison) (hs : OAI.NumberTheory.Vojta.Setup)
  (ht : Truncated) (hr : LogForm.RegularFactorial)
include hp hcomp hs ht hr

/-- No exceptional power. Any bounded integral rounding of the lower
coefficients has the asserted limit, independently of the choice of root. -/
theorem fields (hd : 2 ≤ d) (hx : 1 < x) (ha : IsAlgebraic ℚ x) (hi : InfiniteThreshold x)
    (hc : ∀ i, c i ≠ 0) (hn : disc c ≠ 0) (hv : Rounded x c v) :
    Formula v ((d*(d-1):ℕ) * Real.log x) := by
  obtain ⟨K,_,_,f,_,hg,_⟩ := full (d := d) (by omega) hx ha hi
  have hu := uniform_by_heights hp hcomp hs ht hr f hg
  apply from_fixed hd hx hc hn hv hu
  intro G hG
  exact (fixed_infinite hs ht hr (by omega) hx ha hi G (fun K _ _ => (hG K).squarefree)).2.1

theorem quintics :
    Formula (fun m i => ⌊((3:ℝ)/2)^((i.val+1)*m)⌋ : ℕ → Fin 5 → ℤ)
        (20 * Real.log (3/2)) ∧
    Formula (fun m i => ⌊(splitFive i:ℝ)*((3:ℝ)/2)^((i.val+1)*m)⌋)
        (20 * Real.log (3/2)) := by
  apply quintic_case
  intro a hc hn
  exact fields hp hcomp hs ht hr (by decide) (by norm_num)
    (by simpa using (isAlgebraic_ratCast ℚ (A := ℝ) (3/2)))
    three_halves_infinite hc hn (floor_rounded _ _)

end RPH.Disc
