module

public import RPH.FixedSpecialization
public import RPH.JointApplication
public import RPH.JointRealFive

@[expose] public section


/-! Simultaneous application to all the individually rounded products,
over the frame supplied by the threshold theorem. -/
noncomputable section
open Polynomial Filter RPH.Series RPH.Groups
namespace RPH.Joint

theorem from_threshold {x : ℝ} {k : ℕ} (hx : 1 < x) (ha : IsAlgebraic ℚ x) (hk : 2 ≤ k) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (g : Frame (consecutive x k) L)
      (t : L), g.incl t = x ∧
      (0 < Rank.collapse g.incl t → 2 * Rank.collapse g.incl t ∣ g.M) ∧
      (BelowThreshold g.incl t k → Purity g.s → PoleBound g → EtaleSplits g.s →
        Uniform (consecutive x k) ∧
        ∀ᶠ m : ℕ in atTop,
          Direct (fun i : Set.Icc 2 k => i.val)
            (fun i => rationalFamily (rounded x (splitCoeff i.val) m)) ∧
          ((∏ i : Set.Icc 2 k, rationalFamily (rounded x (splitCoeff i.val) m)).map
            (algebraMap ℚ ℝ)).Splits ∧
          ∃ r : (Σ i : Set.Icc 2 k, Fin i.val) → ℝ, Function.Injective r ∧
            ∀ i a, aeval (r ⟨i,a⟩) (rationalFamily (rounded x (splitCoeff i.val) m)) = 0) := by
  obtain ⟨L,_,_,g,t,he,hd,h⟩ := Specialization.threshold hx ha (k := k) (by omega)
  refine ⟨L,inferInstance,inferInstance,g,t,he,hd,fun hT hp hb hs => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := h hp hb hs _ (boundedRounding_floor _)
  have hu := h₃.mp (h₂.mp (h₁.mp hT))
  exact ⟨hu, rounded_split hx hk hu⟩

end RPH.Joint
