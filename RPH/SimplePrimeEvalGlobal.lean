module

public import RPH.SimplePrimeEvalFull
public import RPH.SimplePrimeEvalPlaces
public import RPH.SimplePrimeBound

@[expose] public section


/-! Assemble the residue classes. Here the geometric and arithmetic inputs
are those of the fixed-field prime bound, with no extra hypotheses on the
specialized Laurent polynomials. -/
noncomputable section
open Filter NumberField RPH.Projection RPH.VojtaUse
open scoped Classical
namespace RPH.SimplePrime
variable {k D : ℕ} {a : ℕ → Fin k → ℝ} {K : Type} [Field K] [NumberField K]
    (f : LocalFrame a K) (setup : OAI.NumberTheory.Vojta.Setup)
    (theoremA : Truncated) (hreg : LogForm.RegularFactorial) (hpos : 0 < f.s)
    (z : ℕ → Fin k → ℤ) (he : Sublinear id (fun n => logErrorAt a n (z n)))
    (G : ℕ → MvPolynomial (Fin k) ℤ) (hd : ∀ n, (G n).totalDegree ≤ D)
    (hsq : ∀ n, Squarefree (MvPolynomial.map (algebraMap ℤ K) (G n)))
    (hx : ∀ i, Sublinear id (fun n => Real.log (max |((G n).coeff i : ℝ)| 1)))

include setup theoremA hreg hpos he hd hsq hx in
theorem moving_away (hr : ∀ c < f.M, ∃ p l, ∃ P : Split (f.W c) p l, RowsRobust f P)
    (T : Finset ℕ) (ht : Weighted.Admissible f (above K T)) :
    let b n := MvPolynomial.eval (z n) (G n)
    (∀ᶠ n in atTop, b n ≠ 0) ∧
    Sublinear id (fun n => logR1 (b n) - untruncated T (b n)) ∧
    Sublinear id (fun n => logsf (b n) - untruncated T (b n)) ∧
    Sublinear id (fun n => lograd (b n) - untruncated T (b n)) := by
  intro b
  choose p l P hp using hr
  have h (c) (hc : c < f.M) := (prime_bound f setup theoremA hreg).eval_class
    hpos hc (P c hc) (hp c hc) z he G hd hsq hx T ht
  exact ⟨eventually_residues f.pos (fun c hc => (h c hc).1),
    sublinear_residues f.pos (fun c hc => (h c hc).2.1),
    sublinear_residues f.pos (fun c hc => (h c hc).2.2.1),
    sublinear_residues f.pos (fun c hc => (h c hc).2.2.2)⟩

include setup theoremA hreg hpos he hd hsq hx in
theorem moving_full (hw : ∀ c < f.M, f.W c = ⊤) :
    let b n := MvPolynomial.eval (z n) (G n)
    (∀ᶠ n in atTop, b n ≠ 0) ∧
    Sublinear id (fun n => logR1 (b n) - Real.log |(b n : ℝ)|) ∧
    Sublinear id (fun n => logsf (b n) - Real.log |(b n : ℝ)|) ∧
    Sublinear id (fun n => lograd (b n) - Real.log |(b n : ℝ)|) := by
  intro b
  have h (c) (hc : c < f.M) := (prime_bound f setup theoremA hreg).eval_class_full
    hpos hc (hw c hc) z he G hd hsq hx
  exact ⟨eventually_residues f.pos (fun c hc => (h c hc).1),
    sublinear_residues f.pos (fun c hc => (h c hc).2.1),
    sublinear_residues f.pos (fun c hc => (h c hc).2.2.1),
    sublinear_residues f.pos (fun c hc => (h c hc).2.2.2)⟩

end RPH.SimplePrime
