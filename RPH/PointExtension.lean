module

public import RPH.Main

@[expose] public section


/-! Evaluation on an affine chart carrying the chosen lifts determines
a map on its entire function field. The base and source charts may
both have denominators. -/
noncomputable section
open Filter RPH.Parameters RPH.GenericGerms
open scoped nonZeroDivisors
namespace RPH.Main
variable {B A T Ω K : Type} [CommRing B] [IsDomain B] [CommRing A]
  [Field T] [Field Ω] [Field K] [Algebra B T] [IsFractionRing B T]
  [Algebra B A] [Algebra B Ω] [Algebra A Ω] [IsFractionRing A Ω] [IsScalarTower B A Ω]
  [Algebra T Ω] [IsScalarTower B T Ω] [FiniteDimensional T Ω]

theorem extension (x : ℕ → A →+* K) (ψ : T →+* Sequences K)
    (h : ∀ b : B, emit K (fun n => x n (algebraMap B A b)) = ψ (algebraMap B T b)) :
    ∃ τ : Ω →+* Sequences K, (∀ a, τ (algebraMap A Ω a) = emit K (fun n => x n a)) ∧
      τ.comp (algebraMap T Ω) = ψ := by
  let e := (emit K).comp (RingHom.pi x)
  have hΩ : Algebra.IsAlgebraic B Ω :=
    ⟨fun y => (IsFractionRing.isAlgebraic_iff B T Ω).mpr (IsAlgebraic.of_finite T y)⟩
  have hA : Algebra.IsAlgebraic B A :=
    Algebra.IsAlgebraic.of_injective (IsScalarTower.toAlgHom B A Ω) (IsFractionRing.injective A Ω)
  have he (a : A⁰) : IsUnit (e a) := by
    obtain ⟨r,hr,s,hs⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := B) a.val).exists_nonzero_dvd a.2
    have hu : IsUnit (e (algebraMap B A r)) := by
      change IsUnit (emit K (fun n => x n (algebraMap B A r)))
      rw [h]
      exact (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective B T)).mpr hr)).map _
    rw [hs,map_mul] at hu
    exact isUnit_of_mul_isUnit_left hu
  let τ : Ω →+* Sequences K := IsLocalization.lift he
  have hτ (a : A) : τ (algebraMap A Ω a) = e a := IsLocalization.lift_eq he a
  refine ⟨τ,hτ,?_⟩
  apply IsLocalization.ringHom_ext B⁰
  ext b
  rw [RingHom.comp_apply,RingHom.comp_apply,RingHom.comp_apply,
    ← IsScalarTower.algebraMap_apply,IsScalarTower.algebraMap_apply B A Ω,hτ]
  exact h b
end RPH.Main
