module

public import RPH.HeightBigFrame
public import RPH.ModelHeightHermitian

@[expose] public section


/-! Regularity of the ratios entering the maximum metric. -/
noncomputable section
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
namespace RPH.ModelHeight.Metric
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {K I : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ sp K} {L : X.Modules}

theorem regular_ratios (d : Metric π L) (s : I → Γ(d.m.ext,⊤)) : d.RegularRatios s := by
  intro U t ht R _ i _ hi
  choose g hg using fun j => Fibre.ratio_on_affine i hi d.b t ht
    (restrictSection d.m (s j))
  exact ⟨g,fun p j => hg j ℂ p⟩

end RPH.ModelHeight.Metric
