module

public import RPH.HeightBoundApply
public import RPH.BoundaryPoints
public import RPH.OrderedGeometricConclusion
public import RPH.OrderedMain

@[expose] public section


/-! The same threshold and simultaneous specialization with the full torus image,
the comparison of three heights and the local height of the pole divisor. -/
noncomputable section
open Polynomial RPH.Covers RPH.Series RPH.VojtaUse RPH.ModelHeight Filter RPH.Joint RPH.Groups
open scoped Classical
namespace RPH.Main

theorem by_heights (hp : BranchPurity) (hcomp : Splitting.Comparison)
    (hs : OAI.NumberTheory.Vojta.Setup) (hv : Truncated) (hr : LogForm.RegularFactorial)
    {X : ℝ} {k : ℕ} (hX : 1 < X) (ha : IsAlgebraic ℚ X) (hk : 0 < k)
    (u : ℕ → Fin k → ℤ) (hu : BoundedRounding (consecutive X k) u) :
    (below X k ↔ UH ℚ u) ∧ (UH ℚ u ↔ AllUH u) ∧ (AllUH u ↔ Uniform (consecutive X k)) := by
  obtain ⟨L,_,_,f,x,he,_,H⟩ := Frame.threshold_of_covers Ordered.Geometric.all_closed hX ha hk
  let _ := f.galois
  rw [threshold_iff he hX,uh_iff,all_iff]
  have st := Specialization.fixed L
  obtain ⟨h₁,h₂,h₃⟩ := H st (Series.lift f st (purity_of_branch hp _)
    (pole_bound_three_heights f.localFrame hs hv hp hr)) (Splitting.etale_splits hcomp) u hu
  refine ⟨⟨h₁.mp,?_⟩,⟨fun h => h₃ (h₂.mp h),fun h => h ℚ⟩,⟨fun h => h₂.mp (h ℚ),h₃⟩⟩
  intro hz h hm
  exact lt_of_not_ge fun hle =>
    BoundaryPoints.failure f.incl hX he hm rfl hle hu (uh_iff.mpr hz)

theorem joint_by_heights (hp : BranchPurity) (hcomp : Splitting.Comparison)
    (hs : OAI.NumberTheory.Vojta.Setup) (hv : Truncated) (hr : LogForm.RegularFactorial)
    {x : ℝ} {k : ℕ} (hx : 1 < x) (ha : IsAlgebraic ℚ x) (hk : 0 < k) (hb : below x k)
    {J : Type} [Fintype J] [Nonempty J]
    (d : J → ℕ) (hd : ∀ i, 2 ≤ d i ∧ d i ≤ k) (c : Coeff) (hc : ∀ i a, c (d i) a ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ m : ℕ in atTop, ∀ (v : Coeff) (u : J → ℤ), Distinct d u →
      (∀ i a, |(v (d i) a:ℝ) - (c (d i) a:ℝ)*(x^m)^(a.val+1)| ≤ Real.exp (ε*m)) →
      (∀ i, |(u i:ℝ)| ≤ Real.exp (ε*m)) →
      Direct d (fun i => rationalFamily (offset (v (d i)) (u i))) := by
  obtain ⟨h₁,h₂,h₃⟩ := by_heights hp hcomp hs hv hr hx ha hk _ (boundedRounding_floor _)
  exact GroupComparison.simultaneous (h₃.mp (h₂.mp (h₁.mp hb))) d hd c hc

variable (hp : BranchPurity) (hc : Splitting.Comparison)
  (hs : OAI.NumberTheory.Vojta.Setup) (hv : Truncated) (hr : LogForm.RegularFactorial)
include hp hc hs hv hr
variable {k : ℕ} {K : Type} [Field K] [NumberField K] {a : Fin k → ℝ}
  (f : Frame a K) {z : ℕ → Fin k → ℤ}

theorem uniform_by_heights (hg : f.Good) : Uniform a :=
  Criteria.uniform hp hc f hg (pole_bound_three_heights f.localFrame hs hv hp hr)

theorem tuple_by_heights (hz : BoundedRounding a z) :
    (f.Good ↔ UH ℚ z) ∧ (UH ℚ z ↔ AllUH z) ∧ (AllUH z ↔ Uniform a) :=
  Criteria.tuple hp hc f (pole_bound_three_heights f.localFrame hs hv hp hr) hz

end RPH.Main
