module

public import RPH.PointNormalization
public import RPH.AlgebraicImage

@[expose] public section


/-! A dominant Laurent tuple of degree at least two has thin image on all
torus points. We normalize in the actual source function field. -/

noncomputable section
open scoped Classical
open IntermediateField Module
namespace RPH.BoundaryPoints
open Image
variable {r s : ℕ} {K : Type} [Field K]

/-- The polynomial algebra in the target coordinates acts on the Laurent ring
by substitution. Its action on the fraction field agrees with the identification
of the rational function field with the field of the tuple. -/
theorem torus_degree [CharZero K] (Y : Fin r → functionsAtTorus s K)
    (hy : AlgebraicIndependent K (fun i => (Y i).val))
    (hd : 2 ≤ finrank (adjoin K (Set.range fun i => (Y i).val)) (Functions s K)) :
    Covers.GeometricThin K
      (Set.range fun t : Fin s → Kˣ => fun i => torusEval t (Y i)) := by
  let : NormalizedGCDMonoid (Params s K) := Classical.arbitrary _
  have : IsIntegrallyClosed (functionsAtTorus s K) :=
    isIntegrallyClosed_of_isLocalization _ (denom s K) (denom_le s K)
  let a := MvPolynomial.eval₂Hom
    ((algebraMap (Params s K) (functionsAtTorus s K)).comp MvPolynomial.C) Y
  have hv : (algebraMap (functionsAtTorus s K) (Functions s K)).comp a =
      (MvPolynomial.aeval (fun i => (Y i).val) : Params r K →ₐ[K] _).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [a, RingHom.comp_apply, MvPolynomial.eval₂Hom_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_C]
      rfl
    · intro i
      simp only [a, RingHom.comp_apply, MvPolynomial.eval₂Hom_X',
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_X]
      rfl
  let F := adjoin K (Set.range fun i => (Y i).val)
  let e : Functions r K ≃+* F := hy.aevalEquivField.toRingEquiv
  let _ : Algebra (Params r K) (functionsAtTorus s K) := a.toAlgebra
  let _ : Algebra (Functions r K) (Functions s K) :=
    ((algebraMap F (Functions s K)).comp e.toRingHom).toAlgebra
  let _ : Algebra (Params r K) (Functions s K) :=
    ((algebraMap (Functions r K) (Functions s K)).comp
      (algebraMap (Params r K) (Functions r K))).toAlgebra
  have : IsScalarTower (Params r K) (Functions r K) (Functions s K) := .of_algebraMap_eq' rfl
  have he : finrank (Functions r K) (Functions s K) = finrank F (Functions s K) :=
    Algebra.finrank_eq_of_equiv_equiv e (RingEquiv.refl _) (RingHom.ext fun _ => rfl)
  have hu : 2 ≤ finrank (Functions r K) (Functions s K) := by rw [he]; exact hd
  have : Module.Free (Functions r K) (Functions s K) := Module.Free.of_divisionRing _ _
  have : FiniteDimensional (Functions r K) (Functions s K) :=
    Module.finite_of_finrank_pos (by omega)
  have h : (RingHom.id (Functions s K)).comp (algebraMap (Params r K) (Functions s K)) =
      (algebraMap (functionsAtTorus s K) (Functions s K)).comp a := by
    rw [hv]
    exact RingHom.ext fun p => hy.aevalEquivField_algebraMap_apply_coe p
  apply Covers.GeometricThin.subset
    (Pointwise.factor_image (A := ↥(functionsAtTorus s K)) hu (RingHom.id _) h)
  rintro _ ⟨t,rfl⟩
  refine ⟨torusEval t,?_⟩
  change (torusEval t).comp a = MvPolynomial.eval (fun i => torusEval t (Y i))
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [a, torusEval_map]
  · intro i
    simp [a]

end RPH.BoundaryPoints
