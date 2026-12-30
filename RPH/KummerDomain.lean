module

public import RPH.KummerChart

@[expose] public section


/-! A finite free root algebra over an integral base is integral
exactly when adjoining a tuple of roots has maximal degree. -/
noncomputable section
open scoped Classical nonZeroDivisors
open Multiplicative
namespace RPH.Kummer
variable {s n : ℕ} {R A L Ω : Type} [CommRing R] [CommRing A] [Algebra R A]
    [Field L] [Algebra R L] [Field Ω] [Algebra L Ω] [Algebra R Ω] [IsScalarTower R L Ω]
    {ι : Type} [Fintype ι]

theorem image_span [Algebra.IsAlgebraic L Ω] (b : Module.Basis ι R A)
    (φ : A →ₐ[R] Ω) (r : Fin s → Ωˣ)
    (hf : ∀ x, φ x ∈ rootField L r) (hg : ∀ i, (r i : Ω) ∈ Set.range φ) :
    Submodule.span L (Set.range (φ ∘ b)) = (rootField L r).toSubalgebra.toSubmodule := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hf _
  unfold rootField
  rw [IntermediateField.adjoin_toSubalgebra,Algebra.adjoin_eq_span]
  have hle : Submonoid.closure (Set.range fun i => (r i : Ω)) ≤ MonoidHom.mrange φ.toMonoidHom := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hg i
  apply Submodule.span_le.mpr
  intro z hz
  obtain ⟨x,rfl⟩ := hle hz
  change φ x ∈ Submodule.span L _
  have h := congrArg φ (b.sum_repr x)
  rw [map_sum] at h
  rw [← h]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul,Algebra.smul_def, IsScalarTower.algebraMap_apply R L Ω,← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

theorem domain_iff [IsDomain R] [IsFractionRing R L] (b : Module.Basis ι R A)
    (φ : A →ₐ[R] Ω) : IsDomain A ↔ LinearIndependent L (φ ∘ b) := by
  have inj : Function.Injective (algebraMap R Ω) := by
    rw [IsScalarTower.algebraMap_eq R L Ω]
    exact (algebraMap L Ω).injective.comp (IsFractionRing.injective R L)
  constructor
  · intro hd
    have : Module.Finite R A := Module.Finite.of_basis b
    have hφ : Function.Injective φ := by
      apply (injective_iff_map_eq_zero φ).mpr
      intro x he
      by_contra hx
      obtain ⟨d,hd,⟨y,hy⟩⟩ := (Algebra.IsIntegral.isIntegral (R := R) x).isAlgebraic.exists_nonzero_dvd
        (mem_nonZeroDivisors_of_ne_zero hx)
      have e := congrArg φ hy
      rw [φ.commutes,map_mul,he,zero_mul] at e
      exact hd ((map_eq_zero_iff _ inj).mp e)
    exact (b.linearIndependent.map' φ.toLinearMap (LinearMap.ker_eq_bot.mpr hφ)).localization L R⁰
  intro h
  have h' : LinearIndependent R (φ ∘ b) := h.restrict_scalars (by
    simpa only [Algebra.smul_def,mul_one] using IsFractionRing.injective R L)
  apply Function.Injective.isDomain φ
  apply (injective_iff_map_eq_zero φ).mpr
  intro x hx
  have he := congrArg φ (b.sum_repr x)
  rw [map_sum,hx] at he
  simp only [map_smul] at he
  have hv := linearIndependent_iff'.mp h' Finset.univ (fun i => b.repr x i) he
  rw [← b.sum_repr x]
  exact Finset.sum_eq_zero (fun i hi => by rw [hv i hi,zero_smul])

theorem chart_degree [IsDomain R] [IsFractionRing R L] [Algebra.IsAlgebraic L Ω]
    {a : Fin s → R} {x : Fin s → A} (hx : Represents a n x) (hn : 0 < n)
    (r : Fin s → Ωˣ) (hr : ∀ i, (r i : Ω)^n = algebraMap R Ω (a i)) :
    IsDomain A ↔ Module.finrank L (rootField L r) = n^s := by
  let I := rootField L r
  let _ : Algebra R I := ((algebraMap L I).comp (algebraMap R L)).toAlgebra
  have : IsScalarTower R L I := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower R I Ω := IsScalarTower.of_algebraMap_eq (fun _ =>
    IsScalarTower.algebraMap_apply R L Ω _)
  let y (i) : I := ⟨r i, IntermediateField.subset_adjoin L _ ⟨i,rfl⟩⟩
  have hy (i) : y i ^ n = algebraMap R I (a i) := by
    apply Subtype.ext
    exact (hr i).trans (IsScalarTower.algebraMap_apply R I Ω _)
  obtain ⟨ψ,hψ,_⟩ := hx.2 I y hy
  let φ := (IsScalarTower.toAlgHom R I Ω).comp ψ
  obtain ⟨b⟩ := chart_basis hx hn
  have hs := image_span (L := L) b φ r (fun z => (ψ z).property)
    (fun i => ⟨x i, congrArg (algebraMap I Ω) (hψ i)⟩)
  rw [domain_iff (L := L) b φ,linearIndependent_iff_card_eq_finrank_span,Set.finrank,hs,
    Fintype.card_fin,eq_comm]
  rfl

end RPH.Kummer
