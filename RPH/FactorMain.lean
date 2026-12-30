module

public import RPH.Main
public import RPH.FactorApply

@[expose] public section


/-! The second proof in Section 7, with the same five general inputs. -/
namespace RPH.Main
open RPH.Series RPH.ModelHeight RPH.VojtaUse

theorem by_conjugates (hp : BranchPurity) (hc : Splitting.Comparison)
    (hs : OAI.NumberTheory.Vojta.Setup) (hv : Truncated) (hr : LogForm.RegularFactorial)
    {k : ℕ} {a : Fin k → ℝ} {K : Type} [Field K] [NumberField K]
    (f : Frame a K) (hg : f.Good) : Uniform a :=
  Factor.uniform f hg (purity_of_branch hp _) (pole_bound_of_divisors f.localFrame hs hv hp hr)
    (Splitting.etale_splits hc)

end RPH.Main
