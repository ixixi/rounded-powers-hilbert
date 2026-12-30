module

public import RPH.ProjectiveChart
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion

@[expose] public section


/-! Embedding a chosen finite type affine model into projective space.
The first projection of the immersion is the specified structure map. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MvPolynomial
namespace RPH.ProjectiveLine
attribute [local instance] CategoryTheory.CategoryStruct.toQuiver
variable (d : ℕ)

abbrev IntegralAffine := Spec (.of (MvPolynomial (Fin d) (ULift.{0} ℤ)))

def changeScalars : IntegralAffine d ≅ Spec (.of (Coord d)) :=
  Scheme.Spec.mapIso (MvPolynomial.mapEquiv (Fin d)
    (ULift.ringEquiv (R := ℤ)).symm).toCommRingCatIso.op

def integralChart : IntegralAffine d ⟶ space d :=
  (changeScalars d).hom ≫ standard d

theorem integralChart_open : IsOpenImmersion (integralChart d) := by
  have := standard_open d
  unfold integralChart
  infer_instance

variable (S : Scheme.{0})

def relativeChart : 𝔸(Fin d; S) ⟶ S ⨯ space d :=
  pullback.map (terminal.from S) (terminal.from (IntegralAffine d))
      (terminal.from S) (terminal.from (space d))
      (𝟙 S) (integralChart d) (𝟙 _) (by simp) (by simp) ≫
    (prodIsoPullback _ _).inv

theorem relativeChart_open : IsOpenImmersion (relativeChart d S) := by
  have h : IsOpenImmersion
      (pullback.map (terminal.from S) (terminal.from (IntegralAffine d))
        (terminal.from S) (terminal.from (space d))
        (𝟙 S) (integralChart d) (𝟙 _) (by simp) (by simp)) :=
    MorphismProperty.pullbackMap (P := @IsOpenImmersion)
      (inferInstance : IsOpenImmersion (𝟙 S)) (integralChart_open d) (by simp) (by simp)
  exact inferInstanceAs (IsOpenImmersion (pullback.map (terminal.from S) (terminal.from (IntegralAffine d))
      (terminal.from S) (terminal.from (space d))
      (𝟙 S) (integralChart d) (𝟙 _) (by simp) (by simp) ≫ (prodIsoPullback S (space d)).inv))

theorem relativeChart_fst : relativeChart d S ≫ prod.fst = 𝔸(Fin d; S) ↘ S := by
  change (pullback.map (terminal.from S) (terminal.from (IntegralAffine d))
      (terminal.from S) (terminal.from (space d))
      (𝟙 S) (integralChart d) (𝟙 _) (by simp) (by simp) ≫
    (prodIsoPullback _ _).inv) ≫ prod.fst = pullback.fst _ _
  simp [pullback.map]

variable (K R : Type) [CommRing K] [CommRing R] [Algebra K R]

def inclusion : Spec (.of (MvPolynomial (Fin d) K)) ⟶ Spec (.of K) ⨯ space d :=
  (AffineSpace.SpecIso (Fin d) (.of K)).inv ≫ relativeChart d _

theorem inclusion_open : IsOpenImmersion (inclusion d K) := by
  have := relativeChart_open d (Spec (.of K))
  unfold inclusion
  infer_instance

theorem inclusion_fst :
    inclusion d K ≫ prod.fst = Spec.map (CommRingCat.ofHom (MvPolynomial.C (σ := Fin d) (R := K))) := by
  rw [inclusion,Category.assoc,relativeChart_fst,AffineSpace.SpecIso_inv_over]

theorem embedding [Algebra.FiniteType K R] :
    ∃ (d : ℕ) (f : Spec (.of R) ⟶ space d),
      IsImmersion (prod.lift (Spec.map (CommRingCat.ofHom (algebraMap K R))) f) := by
  obtain ⟨d,g,hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType K R)
  let p := Spec.map (CommRingCat.ofHom g.toRingHom)
  have hp : IsClosedImmersion p := IsClosedImmersion.spec_of_surjective _ hg
  have := inclusion_open d K
  let i := p ≫ inclusion d K
  have hi : i ≫ prod.fst = Spec.map (CommRingCat.ofHom (algebraMap K R)) := by
    rw [show i = p ≫ inclusion d K by rfl,Category.assoc,inclusion_fst]
    unfold p
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext fun k => g.commutes k
  refine ⟨d,i ≫ prod.snd,?_⟩
  rw [← hi,← prod.comp_lift,prod.lift_fst_snd,Category.comp_id]
  unfold i
  infer_instance

end RPH.ProjectiveLine
