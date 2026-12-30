module

public import RPH.LocalThreshold
public import RPH.CoeffArithmetic
public import RPH.CoeffApply
public import RPH.SparseVisits

@[expose] public section


/-! The coefficient and exponent criteria, including the frequency of visits
and the optimal uniform window on each good residue class. -/
noncomputable section
open RPH.Covers RPH.Series RPH.VojtaUse
namespace RPH
variable {J k h : ℕ} {X : ℝ} {A : Fin J → Fin k → ℝ} {z : ℕ → Fin k → ℤ}
  (hp : BranchPurity) (hc : Splitting.Comparison) (hs : OAI.NumberTheory.Vojta.Setup)
  (hv : Truncated) (hr : LogForm.RegularFactorial)
include hp hc hs hv hr

namespace Coeff

theorem criterion (hX : 1 < X) (ha : IsAlgebraic ℚ X)
    (hA : ∀ j i, IsAlgebraic ℚ (A j i)) : conclusion X A := by
  obtain ⟨K,_,_,f,hf,_⟩ := arithmetic hX ha hA
  intro z hz
  rw [← hf]
  exact Main.local_tuple hp hc hs hv hr f hz

def passes (X : ℝ) (A : Fin J → Fin k → ℝ) (h c : ℕ) : Prop :=
  Module.finrank ℚ (space X A h c) < Main.threshold_rank (X^h)

theorem frequency (hX : 1 < X) (ha : IsAlgebraic ℚ X)
    (hA : ∀ j i, IsAlgebraic ℚ (A j i)) (hi : independent A) (hm : First X h)
    (hz : BoundedRoundingAt (center X A) z) :
    Visits.Maximum z (Visits.rate h (passes X A h)) := by
  obtain ⟨K,_,_,f,_,hf⟩ := arithmetic hX ha hA
  obtain ⟨hd,he⟩ := hf h hm
  rw [← Visits.rate_of_dvd f.pos hd f.GoodAt (passes X A h)
    (fun c h' => (he c h').trans (and_iff_right hi))]
  exact Main.local_frequency hp hc hs hv hr f hz

theorem progression (hX : 1 < X) (ha : IsAlgebraic ℚ X)
    (hA : ∀ j i, IsAlgebraic ℚ (A j i)) (hm : First X h) {c : ℕ} (hch : c < h) :
    independent A ∧ passes X A h c ↔ UniformOn (center X A) {m | m % h = c} := by
  obtain ⟨K,_,_,f,_,hf⟩ := arithmetic hX ha hA
  obtain ⟨hd,he⟩ := hf h hm
  constructor
  · intro h'
    refine uniformOn_of_refinement f.pos hd ?_
    intro j hj heq
    apply (Main.local_residue hp hc hs hv hr f hj).mp
    apply (he j hj).mpr
    rw [heq]
    exact h'
  intro hu
  have hcM := hch.trans_le (Nat.le_of_dvd f.pos hd)
  have heq := he c hcM
  rw [Nat.mod_eq_of_lt hch] at heq
  apply heq.mp
  apply (Main.local_residue hp hc hs hv hr f hcM).mpr
  apply hu.of_subset
  intro m hmc
  change m % f.M = c at hmc
  change m % h = c
  rw [← Nat.mod_mod_of_dvd m hd,hmc,Nat.mod_eq_of_lt hch]

end Coeff

theorem Main.sparse_frequency {D : Fin k → ℕ} (hX : 1 < X) (ha : IsAlgebraic ℚ X)
    (hk : 0 < k) (hD : ∀ i, 0 < D i) (hi : Function.Injective D)
    (hm : Coeff.First X h) (hz : BoundedRounding (powerTuple X D) z) :
    Visits.Maximum z (Sparse.density X D h) :=
  Sparse.frequency hX ha hk hD hi hm (fun f => Main.power_frequency hp hc hs hv hr f hz)

end RPH
