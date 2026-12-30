module

public import RPH.CenterExclusion
public import RPH.LocalInput
public import RPH.Capture
public import RPH.Visits

@[expose] public section


/-! The uniform implication is applied to a frame and to each progression. -/
noncomputable section
open RPH.Covers
open scoped Classical
namespace RPH
variable {k : ℕ} {K : Type} [Field K] [NumberField K]
  {a : ℕ → Fin k → ℝ} {z : ℕ → Fin k → ℤ}

namespace LocalFrame

theorem necessity (f : LocalFrame a K) (u : UniformAt a) : f.Good :=
  Pointwise.necessity f (boundedRoundingAt_floor a) (u.avoid (boundedRoundingAt_floor a) ℚ)

theorem criterion (f : LocalFrame a K) (h : f.Good → UniformAt a)
    (hz : BoundedRoundingAt a z) :
    (f.Good ↔ UH ℚ z) ∧ (UH ℚ z ↔ AllUH z) ∧ (AllUH z ↔ UniformAt a) := by
  have h₁ := Pointwise.necessity f hz
  have h₂ (hu : UH ℚ z) := h (h₁ hu)
  exact ⟨⟨fun g => (h g).avoid hz ℚ,h₁⟩,
    ⟨fun hu => (h₂ hu).avoid hz,fun hu => hu ℚ⟩,
    ⟨fun hu => h₂ (hu ℚ),fun u => u.avoid hz⟩⟩

theorem residue_iff (f : LocalFrame a K) {c : ℕ} (hc : c < f.M)
    (h : (f.residue c).Good → UniformAt (fun n => a (f.M*n+c))) :
    f.GoodAt c ↔ UniformOn a {m | m % f.M = c} := by
  rw [← uniformAt_progression a hc, ← f.residue_good_iff]
  exact ⟨h,(f.residue c).necessity⟩

theorem good_union (f : LocalFrame a K)
    (hr : ∀ c < f.M, f.GoodAt c → UniformOn a {m | m % f.M = c}) :
    UniformOn a {m | f.GoodAt (m % f.M)} := by
  let G := (Finset.range f.M).filter f.GoodAt
  have hu : ∀ c ∈ G, UniformOn a {m | m % f.M = c} := by
    intro c hc
    obtain ⟨hm,hg⟩ := Finset.mem_filter.mp hc
    exact hr c (Finset.mem_range.mp hm) hg
  apply (UniformOn.finite_union G (fun c => {m | m % f.M = c}) hu).of_subset
  intro m hm
  exact Set.mem_iUnion₂.mpr ⟨m%f.M,
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ f.pos), hm⟩,rfl⟩

theorem frequency (f : LocalFrame a K)
    (hu : UniformOn a {m | f.GoodAt (m % f.M)}) (hz : BoundedRoundingAt a z) :
    Visits.Maximum z (Visits.rate f.M f.GoodAt) :=
  Visits.maximum f.pos f.GoodAt (hu.avoid hz)
    (fun _ _ hc => Visits.capture_rounded f hc hz)

end LocalFrame

namespace LocalInput
variable (P : LocalInput k K) {M c : ℕ}

theorem progression_iff (hc : c < M)
    (h : BoundedDiff (fun n => a (M*n+c)) P.center)
    (hu : P.frame.Good → UniformAt P.center) :
    P.frame.GoodAt 0 ↔ UniformOn a {m | m % M = c} := by
  rw [P.uniformOn_iff a hc h,← P.frame_good]
  exact ⟨hu,P.frame.necessity⟩

theorem bad_window (h : BoundedDiff (fun n => a (M*n+c)) P.center)
    (hf : ¬ P.frame.GoodAt 0) (C : ℝ) :
    ∃ T, GeometricThin ℚ T ∧ ∀ m, m % M = c →
      ∀ x, Visits.window a m C x → coords ℚ x ∈ T := by
  obtain ⟨D,hD⟩ := P.window h C
  obtain ⟨T,ht,hT⟩ := Visits.capture P.frame hf D
  refine ⟨T,ht,fun m hm x hx => ?_⟩
  have he : M * (m / M) + c = m := by rw [← hm,Nat.div_add_mod]
  apply hT (m / M) (Nat.mod_one _) x
  apply hD
  rw [he]
  exact hx

end LocalInput
end RPH
