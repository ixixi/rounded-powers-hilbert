module

public import RPH.ProjectiveChart
public import RPH.ModelHeightFrame

@[expose] public section


/-! The two integral homogeneous coordinates on the projective line. -/
noncomputable section
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta RPH.ProjectiveLine
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

structure Pencil where
  H : line.Modules
  lineBundle : IsLine H
  s : Bool → Γ(H,⊤)
  gen : ∀ y : line, ∃ b, Generates H (s b) y trivial
  frame : ∀ x, Generates H (s false) (ProjectiveLine.chart x) trivial
  ratio : ∀ x : sp (Polynomial ℤ), ∃ a : O (ProjectiveLine.chart x),
    germ H (s true) (ProjectiveLine.chart x) trivial = a • germ H (s false) (ProjectiveLine.chart x) trivial ∧
      ProjectiveLine.chart.stalkMap x a =
        (sp (Polynomial ℤ)).presheaf.germ ⊤ x trivial
          ((Scheme.ΓSpecIso (.of (Polynomial ℤ))).inv Polynomial.X)

end RPH.ModelHeight
