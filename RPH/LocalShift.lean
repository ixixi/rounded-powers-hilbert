module

public import RPH.Shift
public import RPH.LocalFrame

@[expose] public section


/-! Projected shifts for the local Laurent charts. -/
noncomputable section
open NumberField
open scoped Classical
namespace RPH
variable {k d : ℕ} {K : Type} [Field K]

namespace LocalFrame
variable [NumberField K] {a : ℕ → Fin k → ℝ} (f : LocalFrame a K)

def projectedValue (π : (Fin k → K) →ₗ[K] (Fin d → K)) (c n : ℕ) : Fin d → K :=
  ∑ u ∈ f.support, (f.value u)^n • f.projected π c u

def shift (π : (Fin k → K) →ₗ[K] (Fin d → K)) (c : ℕ)
    (z : ℕ → Fin k → ℤ) (n : ℕ) : Fin d → K :=
  π (fun j => (z (f.M*n+c) j : K)) - f.projectedValue π c n

theorem shift_clearable (π : (Fin k → K) →ₗ[K] (Fin d → K)) {c : ℕ}
    (hk : LinearMap.ker π = f.W c) (z : ℕ → Fin k → ℤ) (i : Fin d) :
    clearable (fun n => f.shift π c z n i) := by
  have h₁ : clearable (fun n => π (fun j => (z (f.M*n+c) j : K)) i) := by
    rw [show (fun n => π (fun j => (z (f.M*n+c) j : K)) i) =
      (fun n => ∑ j, π (Pi.single j 1) i * (z (f.M*n+c) j : K)) from
        funext fun n => pi_coordinates π _ _]
    exact clearable.sum _ (fun j n => π (Pi.single j 1) i * (z (f.M*n+c) j : K))
      (fun j _ => clearable.term _ _ (fun n => isIntegral_intCast _))
  simp only [shift, Pi.sub_apply, sub_eq_add_neg]
  apply h₁.add
  simp only [projectedValue, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_neg_distrib]
  refine clearable.sum _ (fun u n => -(f.value u ^ n * f.projected π c u i)) ?_
  intro u _
  by_cases hu : f.projected π c u = 0
  · simpa [hu] using (clearable.zero (K := K))
  have hval : IsIntegral ℤ (f.value u) := by
    unfold projected at hu
    split at hu
    next h => exact f.projected_integral π hk h.choose_spec hu
    next => exact (hu rfl).elim
  simp only [mul_comm _ (f.projected π c u i), ← neg_mul]
  exact clearable.term _ _ (fun n => hval.pow n)

theorem shiftsplit (π : (Fin k → K) →ₗ[K] (Fin d → K)) (c : ℕ)
    (z : ℕ → Fin k → ℤ) (σ : K ≃ₐ[ℚ] K) (n : ℕ) :
    f.shift π c z n =
      π (fun j => (z (f.M*n+c) j : K) - σ.symm (f.center (f.M*n+c) j)) +
      ∑ u ∈ f.support, (f.value u)^n •
        (π (f.coeff c (.inl σ) (f.value u)) - f.projected π c u) := by
  have h := congrArg π (f.chart_sum σ c n)
  rw [map_sum] at h
  simp only [map_smul] at h
  simp only [smul_sub, Finset.sum_sub_distrib, h]
  change _ = π ((fun j => (z (f.M*n+c) j : K)) -
    (fun j => σ.symm (f.center (f.M*n+c) j))) + _
  rw [map_sub, sub_add_sub_cancel]
  rfl

theorem shift_bounded (π : (Fin k → K) →ₗ[K] (Fin d → K)) {c : ℕ}
    (hk : LinearMap.ker π = f.W c) {z : ℕ → Fin k → ℤ} (hz : BoundedRoundingAt a z)
    (i : Fin d) (φ : K →+* ℂ) : boundedAt φ (fun n => f.shift π c z n i) := by
  let : IsGalois ℚ K := f.galois
  obtain ⟨τ,rfl⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ)
    f.incl.toRingHom φ (Subsingleton.elim _ _)
  let σ := τ.symm
  let ψ : K →+* ℂ := f.incl.toRingHom.comp σ.toRingEquiv.toRingHom
  let e : Fin k → ℕ → K :=
    fun j n => (z (f.M*n+c) j : K) - σ.symm (f.center (f.M*n+c) j)
  have he (j : Fin k) : boundedAt ψ (e j) := by
    obtain ⟨B,hB⟩ := hz
    refine ⟨B,fun n => ?_⟩
    change ‖f.incl (σ (_ - σ.symm _))‖ ≤ B
    rw [map_sub, map_intCast, σ.apply_symm_apply, map_sub, map_intCast, f.lift_center]
    simpa using (show ‖(((z (f.M*n+c) j : ℝ) - a (f.M*n+c) j : ℝ) : ℂ)‖ ≤ B
      by rw [Complex.norm_real]; exact hB _ j)
  have hep : boundedAt ψ (fun n => π (fun j => e j n) i) := by
    rw [show (fun n => π (fun j => e j n) i) =
      (fun n => ∑ j, π (Pi.single j 1) i * e j n) from
        funext fun n => pi_coordinates π _ _]
    exact boundedAt.sum ψ _ (fun j n => π (Pi.single j 1) i * e j n)
      (fun j _ => (he j).mul _ _)
  simp_rw [f.shiftsplit π c z σ, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply hep.add
  refine boundedAt.sum ψ _ (fun u n => f.value u ^ n *
    (π (f.coeff c (.inl σ) (f.value u)) - f.projected π c u) i) ?_
  intro u _
  by_cases hu : grows f.incl (.inl σ) (f.value u)
  · rw [f.projected_eq π c hk u hu]
    exact ⟨0, by simp⟩
  · have hl : ‖ψ (f.value u)‖ ≤ 1 := le_of_not_gt hu
    have hb : boundedAt ψ (fun n => f.value u ^ n) := by
      refine ⟨1, fun n => ?_⟩
      rw [map_pow, norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hl
    simp only [mul_comm (f.value u ^ _)]
    exact hb.mul _ _

theorem finite_shifts (π : (Fin k → K) →ₗ[K] (Fin d → K)) {c : ℕ}
    (hk : LinearMap.ker π = f.W c) {z : ℕ → Fin k → ℤ} (hz : BoundedRoundingAt a z) :
    (Set.range (f.shift π c z)).Finite := by
  have h (i : Fin d) := (f.shift_clearable π hk z i).finite (f.shift_bounded π hk hz i)
  apply (Set.Finite.pi h).subset
  rintro _ ⟨n,rfl⟩ i _
  exact ⟨n,rfl⟩

end LocalFrame
end RPH
