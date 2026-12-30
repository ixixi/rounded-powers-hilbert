module

public import RPH.CoeffUnionData

@[expose] public section


/-! Finite tests chosen before the rounding, and a single choice of
specialization constants for every subunion of the passing classes. -/
noncomputable section
open RPH.Covers RPH.Series RPH.VojtaUse RPH.GeometricField RPH.Projection
namespace RPH
variable {k M : ℕ} {K : Type} [Field K] [NumberField K]
  {a : ℕ → Fin k → ℝ}

theorem LocalInput.finite_tests (P : Fin M → LocalInput k K) :
    ∃ (d l : Fin M → ℕ)
      (Q : ∀ c, Split ((P c).frame.W 0) (d c) (l c)) (S : Fin M → Finset ℕ),
      (∀ c, d c + l c = k ∧ Module.finrank K (P c).W = l c ∧ ∀ p ∈ S c, p.Prime) ∧
      (∀ c, (P c).frame.GoodAt 0 ↔ checkClass ((P c).frame.pullback (Q c).π 0 1) (S c)) := by
  choose d l hd hl R using fun c => LocalProjection.frame_coordinates (P c).frame 0
  let Q := fun c => (R c).some
  choose S hp he using fun c => class_testAt (P c).frame 0 (Q c)
  exact ⟨d,l,Q,S,fun c => ⟨hd c,by rw [← (P c).frame_W]; exact hl c,hp c⟩,he⟩

namespace Main
open LocalInput
variable (hp : BranchPurity) (hc : Splitting.Comparison)
  (hs : OAI.NumberTheory.Vojta.Setup) (hv : Truncated) (hr : LogForm.RegularFactorial)
  (P : Fin M → LocalInput k K) (hM : 0 < M)
  (ha : ∀ c : Fin M, BoundedDiff (fun n => a (M*n+c.val)) (P c).center)
include hp hc hs hv hr P hM ha

theorem laurent_finite :
    ∃ (d l : Fin M → ℕ)
      (Q : ∀ c, Split ((P c).frame.W 0) (d c) (l c)) (S : Fin M → Finset ℕ),
      (∀ c, d c + l c = k ∧ Module.finrank K (P c).W = l c ∧ ∀ p ∈ S c, p.Prime) ∧
      ∀ z, BoundedRoundingAt a z →
        ((∀ c, checkClass ((P c).frame.pullback (Q c).π 0 1) (S c)) ↔ UH ℚ z) ∧
        (UH ℚ z ↔ AllUH z) ∧ (AllUH z ↔ UniformAt a) := by
  obtain ⟨d,l,Q,S,h,he⟩ := finite_tests P
  refine ⟨d,l,Q,S,h,fun z hz => ?_⟩
  obtain ⟨hi,hu,hg,_⟩ := (laurent_result hp hc hs hv hr P hM ha).2.2.2 z hz
  exact ⟨(forall_congr' he).symm.trans hi,hu,hg⟩

theorem laurent_subunions (B D : ℕ) (hB : 1 ≤ B) (hD : 1 ≤ D) :
    ∃ η : ℝ, 0 < η ∧ ∃ m₀ : ℕ, 1 ≤ m₀ ∧
      ∀ S : Set (Fin M), (∀ c ∈ S, (P c).frame.GoodAt 0) →
      ∀ m : ℕ, m₀ ≤ m → (⟨m%M,Nat.mod_lt _ hM⟩ : Fin M) ∈ S →
      ∀ (z : Fin k → ℤ) (L : Type) [Field L] [NumberField L] (F : Family k L),
        Admissible B D F → costAt a m z F ≤ η * m → Preserved F z := by
  obtain ⟨η,hη,m₀,hm₀,H⟩ := (laurent_result hp hc hs hv hr P hM ha).2.1 B D hB hD
  exact ⟨η,hη,m₀,hm₀,fun _ hS m hm h => H m hm (hS _ h)⟩

end Main
end RPH
