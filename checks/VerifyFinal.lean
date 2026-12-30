module

import RPHInputs
import all RPHInputs.Results
import Lean

/-! Fixed statements for the five witnesses and the four entry points.
Check types before inspecting the transitive axiom dependencies. -/

open Lean
namespace RPH.Check
open RPH.Covers
open scoped Classical

private def expectedI : Prop :=
  ∀ {X : ℝ} {k : ℕ} (_hX : 1 < X) (_ha : IsAlgebraic ℚ X) (_hk : 0 < k)
    (D : Fin k → ℕ) (_hD : ∀ i, 0 < D i) (_hi : Function.Injective D)
    (u : ℕ → Fin k → ℤ) (_hu : BoundedRounding (powerTuple X D) u),
    (Main.below X k ↔ UH ℚ u) ∧ (UH ℚ u ↔ AllUH u) ∧ (AllUH u ↔ Uniform (powerTuple X D))

example : expectedI := @Final.entryI

private def expectedII : Prop :=
  ∀ {k : ℕ} {K : Type} [Field K] [NumberField K] {a : ℕ → Fin k → ℝ}
    (f : LocalFrame a K) {z : ℕ → Fin k → ℤ} (_hz : BoundedRoundingAt a z),
    (f.Good ↔ UH ℚ z) ∧ (UH ℚ z ↔ AllUH z) ∧ (AllUH z ↔ UniformAt a)

example : expectedII := @Final.entryII

private def expectedIII : Prop :=
  ∀ {J k : ℕ} {X : ℝ} {A : Fin J → Fin k → ℝ}
    (_hX : 1 < X) (_ha : IsAlgebraic ℚ X) (_hA : ∀ j i, IsAlgebraic ℚ (A j i)),
    ∀ z : ℕ → Fin k → ℤ, BoundedRoundingAt (Coeff.center X A) z →
      (Coeff.good X A ↔ UH ℚ z) ∧ (UH ℚ z ↔ AllUH z) ∧ (AllUH z ↔ UniformAt (Coeff.center X A))

example : expectedIII := @Final.entryIII

open RPH.SimplePrime RPH.Coeff

private def expectedIV : Prop :=
  ∀ {k J d : ℕ} {X : ℝ} {A : Fin J → Fin k → ℝ}
    {K : Type} [Field K] [NumberField K]
    (w : ℕ → Fin k → ℝ) (_hw : BoundedDiff w (Coeff.center X A))
    (z : ∀ m, admissibleTime X A m → Fin k → ℤ)
    (_he : Sublinear id (fun m => if h : admissibleTime X A m then
      logErrorAt w m (z m h) else 0))
    (G : ∀ m, admissibleTime X A m → MvPolynomial (Fin k) ℤ)
    (_hd : ∀ m h, (G m h).totalDegree ≤ d)
    (_hg : ∀ m h, Squarefree (MvPolynomial.map (algebraMap ℤ (AlgebraicClosure ℚ)) (G m h)))
    (_hx : Sublinear id (fun m => if h : admissibleTime X A m then coefficientLog (G m h) else 0))
    (D : Coeff.Data X A K) (_i : Coeff.independent A),
    let b m := if h : admissibleTime X A m then MvPolynomial.eval (z m h) (G m h) else (1 : ℤ)
    (∀ T : Finset ℕ, Weighted.Admissible D.frame (SimplePrime.above K T) →
      Coeff.agrees b (untruncated T) ∧ Sublinear id (fun m => repeated T (b m))) ∧
    (∀ c < D.frame.M, D.frame.W c = ⊤ →
      (∀ n, admissibleTime X A (D.frame.M*n+c)) ∧
      Coeff.agrees (fun n => b (D.frame.M*n+c)) (fun a => Real.log |(a : ℝ)|)) ∧
    (Disc.InfiniteThreshold X → (∀ m, admissibleTime X A m) ∧
      Coeff.agrees b (fun a => Real.log |(a : ℝ)|))

example : expectedIV := @Final.entryIV


run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let requireProof : Name → Expr → Elab.Command.CommandElabM Unit := fun n expected => do
    let ci ← getConstInfo n
    let matchesType ← if expected.isConst then pure (ci.type == expected)
      else Elab.Command.liftTermElabM do
        Meta.withTransparency .reducible (Meta.isDefEq ci.type expected)
    unless matchesType do
      throwError "Unexpected type for {n}: {ci.type}"
    let axioms ← collectAxioms n
    for a in axioms do
      unless allowed.contains a do throwError "Unapproved axiom {a} for {n}"
    logInfo m!"Verified {n} with axioms {axioms}"
  for (n, goal) in [(``Final.proofP, ``Series.BranchPurity),
                    (``Final.proofC, ``Splitting.Comparison),
                    (``Final.proofS, ``OAI.NumberTheory.Vojta.Setup),
                    (``Final.proofV, ``VojtaUse.Truncated),
                    (``Final.proofF, ``LogForm.RegularFactorial)] do
    requireProof n (mkConst goal)
  for (n, statement) in [(``Final.entryI, ``expectedI), (``Final.entryII, ``expectedII),
                         (``Final.entryIII, ``expectedIII), (``Final.entryIV, ``expectedIV)] do
    let some goal := (← getConstInfo statement).value? | throwError "No type for {n}"
    requireProof n goal
    let some body := (← getConstInfo n).value? (allowOpaque := true)
      | throwError "No proof term for {n}"
    for p in [``Final.proofP,``Final.proofC,``Final.proofS,``Final.proofV,``Final.proofF] do
      let needed := n != ``Final.entryIV || (p != ``Final.proofP && p != ``Final.proofC)
      unless body.getUsedConstants.contains p == needed do
        throwError "Unexpected dependency of {n} on {p}"

end RPH.Check
