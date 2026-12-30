module

public import RPH.ProjectiveChart
public import RPH.ModelHeightCount

@[expose] public section


/-! The counting bound with the actual infinity loci of the projective
coordinate lines. The finite index set also includes inverse characters. -/
noncomputable section
open Filter AlgebraicGeometry CategoryTheory NumberField OAI.NumberTheory.Vojta
open RPH.VojtaUse RPH.Projection RPH.Parameters RPH.GenericGerms RPH.GenericLaurent RPH.Laurent
open RPH.ModelHeight
namespace RPH.ProjectiveLine
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] MvPolynomial.gradedAlgebra chart_open FieldOfDefinition.num

/-- The complement of the common affine chart is exactly the locus
where at least one of the prescribed coordinates is at infinity. -/
theorem infinity {I : Type} {Y : Scheme.{0}} (q : I → (Y ⟶ line)) :
    (commonOpen q (fun _ => chart))ᶜ =
      {y | ∃ i, q i y ∉ Proj.basicOpen (grade 1) (pivot 1)} := by
  ext y
  rw [← chart_range]
  change (¬ ∀ i, q i y ∈ Set.range chart) ↔ ∃ i, q i y ∉ Set.range chart
  exact not_forall

variable {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra K R]
    {X : Scheme.{0}} {π : X ⟶ sp K} (M : CountingModel π)
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} (f : LocalFrame a K) (P : Split (f.W c) p l)
    (z : ℕ → Fin k → ℤ) (m : ℕ → ℕ)
    (i : sp R ⟶ X) (hi : i ≫ π = spMap (algebraMap K R))
    (u : Index f.s l → R) (x : ℕ → R →ₐ[K] K)
    (q : Index f.s l → (M.Y ⟶ line))

theorem count_infinity_zero (hs : Weighted.Admissible f (places M))
    (hq : ∀ b, i ≫ M.j ≫ q b = atValue (u b) ≫ chart)
    (hx : ∀ᶠ n in atTop, ∀ b, x n (u b) = value f P z m n b) :
    ∀ᶠ n in atTop, count M (M.j ⁻¹' {y | ∃ b, q b y ∉ Proj.basicOpen (grade 1) (pivot 1)})
      (definitionField i hi (x n)).desc = 0 := by
  rw [← infinity q]
  exact zero_count M f P z m i hi u x q (fun _ => chart) hs hq hx

end RPH.ProjectiveLine
