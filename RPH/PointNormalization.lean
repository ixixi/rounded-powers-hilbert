module

public import RPH.PointComparison
public import RPH.LogNormalize
public import RPH.LaurentNormal

@[expose] public section


/-! Factorization through the finite normalization on all points,
without discarding the exceptional fibers of a primitive equation. -/
noncomputable section
open scoped Classical
open Module
namespace RPH.Pointwise
variable {k : ℕ} {K E L A R : Type}
  [Field K] [Field E] [Field L] [CommRing A] [CommRing R]

theorem factor [Algebra R E] [Algebra R A] [Algebra A L] [IsFractionRing A L]
    [IsIntegrallyClosed A] (j : E →+* L)
    (h : j.comp (algebraMap R E) = (algebraMap A L).comp (algebraMap R A)) :
    ∃ φ : integralClosure R E →ₐ[R] A,
      ∀ x : integralClosure R E, algebraMap A L (φ x) = j x.val := by
  let _ := ((algebraMap A L).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A L := .of_algebraMap_eq' rfl
  let e : E →ₐ[R] L := { j with commutes' := fun r => DFunLike.congr_fun h r }
  let f := j.comp (algebraMap (integralClosure R E) E)
  have hin := IsFractionRing.injective A L
  have hex (x : integralClosure R E) : f x ∈ (algebraMap A L).range := by
    have ht := (show IsIntegral R x.val from x.property).map e
    exact IsIntegrallyClosed.algebraMap_eq_of_integral (ht.tower_top (A := A))
  obtain ⟨g,hg⟩ := LogForm.lift_ring _ hin f hex
  have hc (r : R) : g (algebraMap R (integralClosure R E) r) = algebraMap R A r := by
    apply hin
    rw [hg]
    exact DFunLike.congr_fun h r
  exact ⟨{ g with commutes' := hc },hg⟩

local notation "R₀" => Params k K
local notation "D₀" => Functions k K

theorem normalization [CharZero K] [Algebra (Params k K) E]
    [Algebra (Functions k K) E] [IsScalarTower (Params k K) (Functions k K) E]
    [FiniteDimensional (Functions k K) E] (hd : 2 ≤ finrank D₀ E) :
    Module.Finite R₀ (integralClosure R₀ E) ∧
    IsFractionRing (integralClosure R₀ E) E ∧
    Covers.GeometricThin K (points k K (integralClosure R₀ E)) := by
  let _ : NormalizedGCDMonoid R₀ := Classical.choice inferInstance
  have : Module.Finite R₀ (integralClosure R₀ E) := IsIntegralClosure.finite R₀ D₀ E _
  have hf : IsFractionRing (integralClosure R₀ E) E :=
    IsIntegralClosure.isFractionRing_of_finite_extension R₀ D₀ E _
  refine ⟨this,hf,chart_image (L := E) ?_ hd⟩
  exact (IsScalarTower.algebraMap_eq R₀ (integralClosure R₀ E) E).symm.trans
    (IsScalarTower.algebraMap_eq R₀ D₀ E)

theorem factor_image [CharZero K] [Algebra (Params k K) E]
    [Algebra (Functions k K) E] [IsScalarTower (Params k K) (Functions k K) E]
    [FiniteDimensional (Functions k K) E] [Algebra (Params k K) A]
    [Algebra A L] [IsFractionRing A L] [IsIntegrallyClosed A]
    (hd : 2 ≤ finrank D₀ E) (j : E →+* L)
    (h : j.comp (algebraMap R₀ E) = (algebraMap A L).comp (algebraMap R₀ A)) :
    Covers.GeometricThin K (points k K A) := by
  obtain ⟨φ,he⟩ := factor j h
  apply Covers.GeometricThin.subset (normalization hd).2.2
  rintro v ⟨p,hp⟩
  exact ⟨p.comp φ.toRingHom,RingHom.ext fun r =>
    (congrArg p (φ.commutes r)).trans (DFunLike.congr_fun hp r)⟩

end RPH.Pointwise

