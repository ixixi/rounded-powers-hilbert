module

public import RPH.ChartCriteria
public import RPH.EdgeOne
public import RPH.EdgeTrace
public import RPH.EdgeSalem
public import RPH.EdgeInfinite

@[expose] public section


/-! Sharp examples using the same geometric inputs as the classification. -/
noncomputable section
open RPH.Series RPH.Covers RPH.ModelHeight RPH.VojtaUse RPH.Edge
namespace RPH.ChartCriteria

def ChartSuccess (a : ℝ) (k : ℕ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (f : Frame (consecutive a k) L),
    f.Good ∧ (BranchCharts f.localFrame →
      Uniform (consecutive a k) ∧ ∀ u, BoundedRounding (consecutive a k) u → AllUH u)

variable (hp : BranchPurity) (hc : Splitting.Comparison)
  (hs : OAI.NumberTheory.Vojta.Setup) (hv : Truncated)
include hp hc hs hv

theorem positive {a : ℝ} {k : ℕ} (ha : Success a k) : ChartSuccess a k := by
  obtain ⟨L,_,_,f,hg,H⟩ := ha
  exact ⟨L,inferInstance,inferInstance,f,hg,fun hb => H (Specialization.fixed L)
    (purity_of_branch hp _) (pole_bound f.localFrame hs hv hb) (Splitting.etale_splits hc)⟩

theorem one_criterion {a : ℝ} (ha : 1 < a) (halg : IsAlgebraic ℚ a) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (f : Frame (consecutive a 1) L),
      (f.Good ↔ ¬Obstruction a) ∧
      (BranchCharts f.localFrame → ∀ u, BoundedRounding (consecutive a 1) u →
          (¬UH ℚ u ↔ Obstruction a) ∧ (UH ℚ u ↔ Uniform (consecutive a 1)) ∧
          (UH ℚ u ↔ AllUH u)) := by
  obtain ⟨L,_,_,f,hg,H⟩ := Edge.one_criterion ha halg
  exact ⟨L,inferInstance,inferInstance,f,hg,fun hb => H (Specialization.fixed L)
    (purity_of_branch hp _) (pole_bound f.localFrame hs hv hb) (Splitting.etale_splits hc)⟩

theorem examples :
    Failure (Real.sqrt 2) 1 ∧ Failure Real.goldenRatio 1 ∧
    ChartSuccess (1+Real.sqrt 3) 1 ∧ Failure (1+Real.sqrt 3) 2 ∧
    ChartSuccess largest 1 ∧ Failure largest 2 ∧
    ∀ k, 0 < k → ChartSuccess (3/2) k ∧ ChartSuccess cubeRoot k := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := quadratic_examples
  exact ⟨h₁,h₂,positive hp hc hs hv h₃,h₄,positive hp hc hs hv salem_boundary.1,salem_boundary.2,
    fun k hk => ⟨positive hp hc hs hv (three_halves.2 k hk),positive hp hc hs hv (seven_fifths.2.2.2 k hk)⟩⟩

end RPH.ChartCriteria
