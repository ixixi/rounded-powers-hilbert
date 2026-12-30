module

public import RPH.SimplePrimeSpace
public import RPH.SimplePrimeEvalFamily

@[expose] public section


/-! Fixed integral polynomials reduced over the algebraic closure. -/

noncomputable section
open Filter RPH.VojtaUse
namespace RPH.SimplePrime
variable {k : ℕ} {a : ℕ → Fin k → ℝ} {K : Type} [Field K] [NumberField K]
  {z : ℕ → Fin k → ℤ} (f : LocalFrame a K)

theorem full_geometric (setup : OAI.NumberTheory.Vojta.Setup)
    (theoremA : Truncated) (hreg : LogForm.RegularFactorial)
    (hw : ∀ c < f.M, f.W c = ⊤) (hz : Sublinear id (fun m => logErrorAt a m (z m)))
    (G : MvPolynomial (Fin k) ℤ)
    (hG : Squarefree (MvPolynomial.map (algebraMap ℤ (AlgebraicClosure ℚ)) G)) :
    let b n := MvPolynomial.eval (z n) G
    (∀ᶠ n in atTop, b n ≠ 0) ∧
    Sublinear id (fun n => logR1 (b n) - Real.log |(b n:ℝ)|) ∧
    Sublinear id (fun n => logsf (b n) - Real.log |(b n:ℝ)|) ∧
    Sublinear id (fun n => lograd (b n) - Real.log |(b n:ℝ)|) :=
  full_space f setup theoremA hreg hw hz G (squarefree_over K G hG)

end RPH.SimplePrime
