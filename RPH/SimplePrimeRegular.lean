module

public import RPH.ModelHeightConclude

@[expose] public section


/-! Local equations of both logarithmic bundles around a common reduction. -/
noncomputable section
open Filter CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.ModelHeight RPH.Box RPH.Moving RPH.Projection RPH.GenericBounds
open scoped Classical
namespace RPH.SimplePrime
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {K : Type} [Field K] [NumberField K]
    {X : Scheme.{0}} {π : X ⟶ sp K} {L L' B A : X.Modules}
    (d : Metric π L) (d' : Metric π L') (b : Metric π B) (e : Metric π A)
    (x : Pt π K) (r r₁ s t : K) (S : Finset (FinitePlace K))

def TwinRegularAt (C : ℕ) (u : K) : Prop :=
  ∀ v ∉ S, ∃ r' r₁' s' t', d.Equation x r v r' ∧ d'.Equation x r₁ v r₁' ∧
    b.Equation x s v s' ∧ e.Equation x t v t' ∧
    v (r' * s') ≤ 1 ∧ v (r₁' * s') ≤ 1 ∧ v t' ≤ 1 ∧
    v (u * ((r₁' * s') * ((r' * s') ^ C * t'))) ≤ 1

end RPH.SimplePrime
