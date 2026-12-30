module

public import RPH.AppliedHeights
public import RPH.LocalCriteria
public import RPH.LocalWindow
public import RPH.LocalFinite

@[expose] public section


/-! The local criterion, with the same five external inputs as the power case. -/
noncomputable section
open RPH.Series RPH.VojtaUse RPH.ModelHeight RPH.Covers
namespace RPH.Main
variable (hp : BranchPurity) (hc : Splitting.Comparison)
  (hs : OAI.NumberTheory.Vojta.Setup) (hv : Truncated) (hr : LogForm.RegularFactorial)
include hp hc hs hv hr
variable {k : ℕ} {K : Type} [Field K] [NumberField K] {a : ℕ → Fin k → ℝ}
  (f : LocalFrame a K) {z : ℕ → Fin k → ℤ}

theorem local_uniform (hg : f.Good) : UniformAt a :=
  Series.uniformAt f (Specialization.fixed K) hg (purity_of_branch hp _)
    (pole_bound_three_heights f hs hv hp hr) (Splitting.etale_splits hc)

theorem local_tuple (hz : BoundedRoundingAt a z) :
    (f.Good ↔ UH ℚ z) ∧ (UH ℚ z ↔ AllUH z) ∧ (AllUH z ↔ UniformAt a) :=
  f.criterion (local_uniform hp hc hs hv hr f) hz

theorem local_residue {c : ℕ} (h : c < f.M) :
    f.GoodAt c ↔ UniformOn a {m | m % f.M = c} :=
  f.residue_iff h (local_uniform hp hc hs hv hr _)

theorem local_union : UniformOn a {m | f.GoodAt (m % f.M)} :=
  f.good_union (fun _ h => (local_residue hp hc hs hv hr f h).mp)

theorem local_frequency (hz : BoundedRoundingAt a z) :
    Visits.Maximum z (Visits.rate f.M f.GoodAt) :=
  f.frequency (local_union hp hc hs hv hr f) hz

theorem power_frequency {b : Fin k → ℝ} (g : Frame b K)
    (hz : BoundedRounding b z) : Visits.Maximum z (Visits.rate g.M g.GoodAt) := by
  have he : g.localFrame.GoodAt = g.GoodAt := funext fun c => propext (g.localFrame_goodAt c)
  rw [← he]
  exact local_frequency hp hc hs hv hr g.localFrame hz

theorem laurent_progression (P : LocalInput k K) {M c : ℕ} (h : c < M)
    (hb : BoundedDiff (fun n => a (M*n+c)) P.center) :
    P.frame.GoodAt 0 ↔ UniformOn a {m | m % M = c} :=
  P.progression_iff h hb (local_uniform hp hc hs hv hr P.frame)

open GeometricField Projection in
theorem local_finite :
    ∃ (d l : Fin f.M → ℕ)
      (P : ∀ c : Fin f.M, Split (f.W c) (d c) (l c)) (S : Fin f.M → Finset ℕ),
      (∀ c, d c + l c = k ∧ Module.finrank K (f.W c) = l c ∧ ∀ p ∈ S c, p.Prime) ∧
      (∀ z, BoundedRoundingAt a z →
        ((∀ c, checkClass (f.pullback (P c).π c 1) (S c)) ↔ UH ℚ z) ∧
          (UH ℚ z ↔ AllUH z) ∧ (AllUH z ↔ UniformAt a)) := by
  obtain ⟨d,l,P,S,hS,hg⟩ := finite_criterionAt f
  refine ⟨d,l,P,S,hS,fun z hz => ?_⟩
  rw [← hg]
  exact local_tuple hp hc hs hv hr f hz

end RPH.Main
