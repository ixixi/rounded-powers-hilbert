-- Modified for RPH, Lean 4.35.0 and mathlib 56a00585. See the vendor README.
module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.SingularCech.SimplexComponent

@[expose] public section

open CategoryTheory AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType.Artin

/-- **The analytic path-component comparison** of a complex scheme. -/
def AnalyticPathComponents (Z : Over SpecC) : Prop :=
  Function.Surjective (fun x : Pt Z.hom => ConnectedComponents.mk (ptEval Z.hom x)) ∧
    ∀ x y : Pt Z.hom, Joined x y ↔
      ConnectedComponents.mk (ptEval Z.hom x) = ConnectedComponents.mk (ptEval Z.hom y)

end StableAdams.EtaleHomotopyType.Artin
