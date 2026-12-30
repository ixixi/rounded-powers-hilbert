-- Modified for RPH, Lean 4.35.0 and mathlib 56a00585. See the vendor README.
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.DegreeZero
import StableAdams.AlgebraicGeometry.Analytification.Connected.IrreducibleAffine
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Analytic path components of complex schemes locally of finite type

A restatement of
`StableAdams.AlgebraicPermutativeCategories.AffineCore.analyticPathComponents_lft`
for `Artin.AnalyticPathComponents`, which has the same body as
`StableAdams.AlgebraicPermutativeCategories.AnalyticPathComponents`.

* `analyticPathComponents_lft`: `AnalyticPathComponents Y` for every `Y` locally of finite type over
  `Spec ℂ` (`Scheme.{0}`, actual evaluation/chart topology);
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType.Artin

theorem analyticPathComponents_lft (Y : Over StableAdams.AlgebraicPermutativeCategories.SpecC)
    [LocallyOfFiniteType Y.hom] : AnalyticPathComponents Y :=
  StableAdams.AlgebraicPermutativeCategories.AffineCore.analyticPathComponents_lft Y

end StableAdams.EtaleHomotopyType.Artin
