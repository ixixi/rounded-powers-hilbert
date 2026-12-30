module

public import RPH.JointDirect
public import RPH.CriticalForms
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

@[expose] public section


/-! The geometric input at a single degree, with all its shifts and
one new variable. -/
noncomputable section
open Polynomial
namespace RPH.Joint

def Geometric : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (I : Type) [Fintype I] (v : Fin (d-1) → ℂ),
    AlgebraicIndependent ℚ v → ∀ (a b : ℤ), a ≠ 0 → ∀ u : I → ℤ, Function.Injective u →
      Function.Surjective (blocks (fun i =>
        (Critical.form d v).map RatFunc.C + C ((a : RatFunc ℂ) * RatFunc.X + (b : RatFunc ℂ) + (u i : RatFunc ℂ))))

end RPH.Joint
