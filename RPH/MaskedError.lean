module

public import RPH.CenterShift
public import RPH.Limits
public import RPH.PrimeSupplement

@[expose] public section


/-! A bounded change of center preserves the small-error hypothesis on any
set of observation times. Apply this before extending the prime-divisor data. -/
noncomputable section
open scoped Classical
namespace RPH

/-- At time `m j`, the integer point is supplied only if `S (m j)` holds.
The denominator in both limits is the actual time `m j`. -/
theorem BoundedDiff.masked_logErrorAt_iff {k : ℕ} {a b : ℕ → Fin k → ℝ}
    (h : BoundedDiff a b) {m : ℕ → ℕ} (hm : StrictMono m)
    (S : ℕ → Prop) (z : ∀ j, S (m j) → Fin k → ℤ) :
    Sublinear m (fun j => if e : S (m j) then logErrorAt a (m j) (z j e) else 0) ↔
    Sublinear m (fun j => if e : S (m j) then logErrorAt b (m j) (z j e) else 0) := by
  have transfer {u v : ℕ → Fin k → ℝ} (huv : BoundedDiff u v)
      (hu : Sublinear m (fun j => if e : S (m j) then logErrorAt u (m j) (z j e) else 0)) :
      Sublinear m (fun j => if e : S (m j) then logErrorAt v (m j) (z j e) else 0) := by
    obtain ⟨C,hC⟩ := huv.symm.log_le
    refine (hu.add (sublinear_const hm |C|)).mono ?_ ?_
    · intro j
      split
      · exact logErrorAt_nonneg _ _ _
      · exact le_rfl
    · intro j
      by_cases e : S (m j)
      · simp only [dite_eq_left e]
        exact (hC _ _).trans (add_le_add le_rfl (le_abs_self _))
      · simp only [dite_eq_right e,zero_add,abs_nonneg]
  exact ⟨transfer h,transfer h.symm⟩

namespace Coeff
open SimplePrime VojtaUse
variable {k J d : ℕ} {X : ℝ} {A : Fin J → Fin k → ℝ} {K : Type} [Field K] [NumberField K]

/-- All conclusions on the good times with the error measured at the given
centers `w`. Only the error estimate is transferred to the exact sums. -/
theorem Data.simple_primes_on_good_of_boundedDiff
    (setup : OAI.NumberTheory.Vojta.Setup) (trunc : Truncated) (reg : LogForm.RegularFactorial)
    (w : ℕ → Fin k → ℝ) (hw : BoundedDiff w (center X A))
    (z : ∀ m, admissibleTime X A m → Fin k → ℤ)
    (he : Sublinear id (fun m => if h : admissibleTime X A m then
      logErrorAt w m (z m h) else 0))
    (G : ∀ m, admissibleTime X A m → MvPolynomial (Fin k) ℤ)
    (hd : ∀ m h, (G m h).totalDegree ≤ d)
    (hg : ∀ m h, Squarefree (MvPolynomial.map (algebraMap ℤ (AlgebraicClosure ℚ)) (G m h)))
    (hx : Sublinear id (fun m => if h : admissibleTime X A m then coefficientLog (G m h) else 0))
    (D : Data X A K) (i : independent A) :
    let b m := if h : admissibleTime X A m then MvPolynomial.eval (z m h) (G m h) else (1 : ℤ)
    (∀ T : Finset ℕ, Weighted.Admissible D.frame (above K T) →
      agrees b (untruncated T) ∧ Sublinear id (fun m => repeated T (b m))) ∧
    (∀ c < D.frame.M, D.frame.W c = ⊤ →
      (∀ n, admissibleTime X A (D.frame.M*n+c)) ∧
      agrees (fun n => b (D.frame.M*n+c)) (fun a => Real.log |(a : ℝ)|)) ∧
    (Disc.InfiniteThreshold X → (∀ m, admissibleTime X A m) ∧
      agrees b (fun a => Real.log |(a : ℝ)|)) :=
  Data.simple_primes_on_good setup trunc reg z
    ((hw.masked_logErrorAt_iff strictMono_id (admissibleTime X A) z).mp he) G hd hg hx D i

end Coeff
end RPH
