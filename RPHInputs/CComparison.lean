module

public import RPHInputs.CClassification
public import RPHInputs.CGeometry
public import RPHInputs.CFibres

@[expose] public section


/-! The comparison input for every connected complex affine base. -/
noncomputable section
open StableAdams.AlgebraicPermutativeCategories
namespace RPH.Splitting

namespace Complex
variable {R X : Type} [CommRing R] [Algebra ℂ R] [TopologicalSpace X]

/-- The chart has precisely the evaluation topology on complex points. -/
def chartHomeo (ev : X → R →ₐ[ℂ] ℂ) (hv : PointChart ev) : X ≃ₜ AffPt R where
  toEquiv := Equiv.ofBijective ev hv.1
  continuous_toFun := (AffPt.continuous_iff ev).mpr ((hv.2 X id).mp continuous_id)
  continuous_invFun := by
    let u := Equiv.ofBijective ev hv.1
    refine (hv.2 (AffPt R) u.symm).mpr fun r => ?_
    change Continuous fun y => u (u.symm y) r
    simp only [u.apply_symm_apply]
    exact AffPt.continuous_apply r

variable [Algebra.FiniteType ℂ R] [PathConnectedSpace X]

/-- Use the same fibre representation for the product, base change and
isomorphism reflection clauses. -/
def data (e : X ≃ₜ AffPt R) (x : X) : ComparisonData e x where
  mon B _ _ _ _ := sheets (covering e B).1 x ((covering e B).2 x)
  constant ι _ := by
    obtain ⟨s,hs,hb⟩ := piSections e x ι
    exact constantMatches (covering e (ι → R)).1 x ((covering e (ι → R)).2 x) ι s hs hb
  pullback B _ _ _ _ a f hf ha := by
    obtain ⟨g,hg,d,hd⟩ := pullFibres e x B a f hf ha
    exact pullMatches (covering e (Pull B a.toRingHom)).1 (covering e B).1 x
      ((covering e (Pull B a.toRingHom)).2 x) ((covering e B).2 x) f hf g hg d hd
  reflect A B _ _ _ _ _ _ _ _ hm := by
    have := localPath R
    have : LocallyPathConnectedSpace X := e.symm.locallyPathConnectedSpace
    obtain ⟨i⟩ := matchesIso (covering e A).1 (covering e B).1 x
      ((covering e A).2 x) ((covering e B).2 x) hm
    obtain ⟨σ,hσ⟩ := homeoOfIso (covering e A).1 (covering e B).1 i
    exact reflectIso e A B σ hσ
end Complex

/-- Comparison of finite étale algebras over a complex affine base with their
finite monodromy actions, in the form used by the splitting theorem. -/
theorem comparison : Comparison := by
  intro R _ _ _ X _ _ ev x hv
  exact ⟨Complex.data (Complex.chartHomeo ev hv) x⟩

end RPH.Splitting
