module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section


/-! The projective spaces over the integers used to compactify the affine
chart and its individual coordinates. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MvPolynomial
namespace RPH.ProjectiveLine
attribute [local instance] MvPolynomial.gradedAlgebra
variable (d : ℕ)

abbrev Forms := MvPolynomial (Fin (d + 1)) ℤ
abbrev grade := homogeneousSubmodule (Fin (d + 1)) ℤ
abbrev space : Scheme.{0} := Proj (grade d)

theorem finite_type : Algebra.FiniteType (grade d 0) (Forms d) := by
  let := IsScalarTower.of_algebraMap_eq' (R := ℤ) (S := ↥(grade d 0)) (A := Forms d)
    (RingHom.ext_int _ _)
  exact Algebra.FiniteType.of_restrictScalars_finiteType ℤ _ _

def degreeZero : ℤ ≃+* (grade d 0) := by
  refine RingEquiv.ofBijective (algebraMap ℤ (grade d 0)) ?_
  have he (z : ℤ) : (algebraMap ℤ (grade d 0) z : Forms d) = algebraMap ℤ (Forms d) z :=
    DFunLike.congr_fun
      (RingHom.ext_int ((algebraMap (grade d 0) (Forms d)).comp (algebraMap ℤ (grade d 0)))
        (algebraMap ℤ (Forms d))) z
  constructor
  · intro z w hz
    apply MvPolynomial.C_injective (σ := Fin (d + 1))
    change algebraMap ℤ (Forms d) z = algebraMap ℤ (Forms d) w
    rw [← he,← he,hz]
  · intro a
    have h : (a : Forms d) ∈ homogeneousSubmodule (Fin (d + 1)) ℤ 0 := a.property
    rw [homogeneousSubmodule_zero,Submodule.mem_one] at h
    obtain ⟨z,hz⟩ := h
    exact ⟨z,Subtype.ext ((he z).trans hz)⟩

def baseIso : Spec (.of (grade d 0)) ≅ ⊤_ Scheme.{0} :=
  Scheme.Spec.mapIso (degreeZero d).toCommRingCatIso.op ≪≫
    specZIsTerminal.uniqueUpToIso terminalIsTerminal

theorem space_proper : IsProper (terminal.from (space d)) := by
  have := finite_type d
  rw [show terminal.from (space d) = Proj.toSpecZero (grade d) ≫ (baseIso d).hom by
    exact Subsingleton.elim _ _]
  infer_instance

abbrev line : Scheme.{0} := space 1

theorem proper : IsProper (terminal.from line) := space_proper 1

end RPH.ProjectiveLine
