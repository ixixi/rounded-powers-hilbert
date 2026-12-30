-- Modified for RPH, Lean 4.35.0 and mathlib 56a00585. See the vendor README.
module

public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.Atlas
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.AlgebraicTopology.SingularSet
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The functor of analytic points on complex schemes
-/

open CategoryTheory AlgebraicGeometry Opposite Simplicial Topology

namespace StableAdams.AlgebraicPermutativeCategories

/-- The analytic point-space functor on complex schemes `X ⟶ Spec ℂ`. -/
noncomputable def ptFunctor : Over SpecC ⥤ TopCat.{0} where
  obj X := TopCat.of (Pt X.hom)
  map {X Y} f := TopCat.ofHom ⟨Pt.map X.hom f.left (Over.w f), continuous_Pt_map _ _ _ _⟩
  map_id X := by
    ext x
    exact Category.comp_id _
  map_comp f g := by
    ext x
    exact (Category.assoc _ _ _).symm

end StableAdams.AlgebraicPermutativeCategories
