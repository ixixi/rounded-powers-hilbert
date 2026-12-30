module

public import RPH.SplitComparison
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology

@[expose] public section


noncomputable section
open StableAdams.AlgebraicPermutativeCategories
namespace RPH.Splitting.Complex

abbrev Points (R : Type) [CommRing R] [Algebra ℂ R] (B : Type) [CommRing B] [Algebra R B] :=
  letI := Algebra.compHom B (algebraMap ℂ R)
  AffPt B

instance pointsTopology (R : Type) [CommRing R] [Algebra ℂ R] (B : Type) [CommRing B]
    [Algebra R B] : TopologicalSpace (Points R B) :=
  letI := Algebra.compHom B (algebraMap ℂ R)
  inferInstanceAs (TopologicalSpace (AffPt B))

variable {R X : Type} [CommRing R] [Algebra ℂ R] [TopologicalSpace X]

def proj (e : X ≃ₜ AffPt R) (B : Type) [CommRing B] [Algebra R B] : Points R B → X :=
  letI := Algebra.compHom B (algebraMap ℂ R)
  letI : IsScalarTower ℂ R B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  e.symm ∘ AffPt.comap (IsScalarTower.toAlgHom ℂ R B)

end RPH.Splitting.Complex
