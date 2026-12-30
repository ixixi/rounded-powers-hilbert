module

public import RPH.SimplePrimeFixed
public import RPH.SimplePrimeBound
public import RPH.SimplePrimeEval
public import RPH.SimplePrimeEvalAffine

@[expose] public section


/-! The three prime estimates for fixed polynomials in full affine charts. -/

noncomputable section
open NumberField Filter RPH.GenericLaurent RPH.VojtaUse
open scoped Classical Topology
namespace RPH.SimplePrime
variable {k c : ℕ} {a : ℕ → Fin k → ℝ} {K : Type} [Field K] [NumberField K]
  {z : ℕ → Fin k → ℤ} {f : LocalFrame a K}

/-- A full affine chart in a single residue is enough on that residue. -/
theorem PrimeBound.fixed_residue (H : PrimeBound f) (hpos : 0 < f.s)
    (hc : c < f.M) (hw : f.W c = ⊤)
    (hz : Sublinear id (fun m => logErrorAt a m (z m)))
    (G : MvPolynomial (Fin k) ℤ) (hG : Squarefree (MvPolynomial.map (algebraMap ℤ K) G)) :
    let b n := MvPolynomial.eval (z (f.M*n+c)) G
    (∀ᶠ n in atTop, b n ≠ 0) ∧
    Sublinear id (fun n => logR1 (b n) - Real.log |(b n:ℝ)|) ∧
    Sublinear id (fun n => logsf (b n) - Real.log |(b n:ℝ)|) ∧
    Sublinear id (fun n => lograd (b n) - Real.log |(b n:ℝ)|) := by
  intro b
  have hm : StrictMono (fun n => f.M*n+c) :=
    fun _ _ h => Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h f.pos) _
  let _ : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have hsq := Disc.affine_squarefree f.s _ hG
  exact H.eval_all hpos hc (fullSplit hw) z strictMono_id (hz.restrict hm)
    (constantGerm K) (finite_constant K) (fun _ => rfl) small_constant
    _ hsq.ne_zero hsq b (observe_fixed f hw z G) (theta_affine f (fullSplit hw) _)

theorem fixed_full (f : LocalFrame a K) (setup : OAI.NumberTheory.Vojta.Setup)
    (theoremA : Truncated) (hreg : LogForm.RegularFactorial)
    (hpos : 0 < f.s) (hw : ∀ c < f.M, f.W c = ⊤)
    (hz : Sublinear id (fun m => logErrorAt a m (z m)))
    (G : MvPolynomial (Fin k) ℤ) (hG : Squarefree (MvPolynomial.map (algebraMap ℤ K) G)) :
    let b n := MvPolynomial.eval (z n) G
    (∀ᶠ n in atTop, b n ≠ 0) ∧
    Sublinear id (fun n => logR1 (b n) - Real.log |(b n:ℝ)|) ∧
    Sublinear id (fun n => logsf (b n) - Real.log |(b n:ℝ)|) ∧
    Sublinear id (fun n => lograd (b n) - Real.log |(b n:ℝ)|) := by
  intro b
  have h (c) (hc : c < f.M) :=
    (prime_bound f setup theoremA hreg).fixed_residue hpos hc (hw c hc) hz G hG
  exact ⟨eventually_residues f.pos (fun c hc => (h c hc).1),
    sublinear_residues f.pos (fun c hc => (h c hc).2.1),
    sublinear_residues f.pos (fun c hc => (h c hc).2.2.1),
    sublinear_residues f.pos (fun c hc => (h c hc).2.2.2)⟩

end RPH.SimplePrime
