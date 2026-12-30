module

public import RPH.Projection
public import RPH.LocalShift

@[expose] public section


/-! Local Laurent projections and their rational values. -/
noncomputable section
open NumberField IsDedekindDomain Module
open scoped Classical
namespace RPH.LocalProjection
open RPH.Projection (Split coordinates rational_commutes)
variable {k d l : ℕ} {K : Type} [Field K] [NumberField K]

theorem frame_coordinates {a : ℕ → Fin k → ℝ} (f : LocalFrame a K) (c : ℕ) :
    ∃ d l, d + l = k ∧ Module.finrank K (f.W c) = l ∧ Nonempty (Split (f.W c) d l) := by
  let := f.galois
  exact coordinates _ (fun σ _ h => f.stable c σ h)

variable {a : ℕ → Fin k → ℝ} (f : LocalFrame a K)
  {π : (Fin k → K) →ₗ[K] (Fin d → K)} {c : ℕ}

/-- Extraneous support entries need not be Galois invariant.
Only the active summands are permuted. -/
def active (f : LocalFrame a K) (π : (Fin k → K) →ₗ[K] (Fin d → K)) (c : ℕ) :=
  f.support.filter fun u => f.projected π c u ≠ 0

theorem active_conjugate (hk : LinearMap.ker π = f.W c)
    (hp : Frame.RationalProjection π) (σ : K ≃ₐ[ℚ] K)
    (u : Fin f.s → ℤ) (hu : u ∈ active f π c) :
    ∃ t ∈ active f π c, f.value t = σ (f.value u) ∧
      f.projected π c t = σ ∘ f.projected π c u := by
  have hn := (Finset.mem_filter.mp hu).2
  have h : ∃ v, grows f.incl v (f.value u) := by
    by_contra h
    exact hn (by simp [LocalFrame.projected,h])
  obtain ⟨v,hv⟩ := h
  obtain ⟨w,hw,ew⟩ := f.conjugate_chart c σ hv
  have hx : ∃ t ∈ f.support, f.value t = σ (f.value u) := by
    rw [f.projected_eq π c hk u hv] at hn
    apply f.support_of_chart (v := w) (c := c)
    rw [ew]
    intro h
    apply hn
    have hz : f.coeff c v (f.value u) = 0 := by
      funext i
      apply σ.injective
      exact (congrFun h i).trans (map_zero σ).symm
    rw [hz,map_zero]
  obtain ⟨t,ht,he⟩ := hx
  have et : f.projected π c t = σ ∘ f.projected π c u := by
    have hwt : grows f.incl w (f.value t) := he ▸ hw
    rw [f.projected_eq π c hk t hwt,he,ew,rational_commutes hp,f.projected_eq π c hk u hv]
  refine ⟨t,Finset.mem_filter.mpr ⟨ht,?_⟩,he,et⟩
  intro h0
  apply hn
  funext i
  apply σ.injective
  exact (congrFun (et.symm.trans h0) i).trans (map_zero σ).symm

theorem projected_active (π : (Fin k → K) →ₗ[K] (Fin d → K)) (c n : ℕ) (j : Fin d) :
    f.projectedValue π c n j =
      ∑ u ∈ active f π c, (f.value u)^n * f.projected π c u j := by
  simp only [LocalFrame.projectedValue,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro u hu h
  have he : f.projected π c u = 0 := not_ne_iff.mp (fun hn => h (Finset.mem_filter.mpr ⟨hu,hn⟩))
  simp [he]

theorem projected_fixed (hk : LinearMap.ker π = f.W c) (hp : Frame.RationalProjection π)
    (n : ℕ) (j : Fin d) (σ : K ≃ₐ[ℚ] K) :
    σ (f.projectedValue π c n j) = f.projectedValue π c n j := by
  rw [projected_active,map_sum]
  choose g hg he hproj using active_conjugate f hk hp σ
  apply Finset.sum_bij g hg
  · intro u hu v hv h
    apply f.value_injective
    apply σ.injective
    rw [← he u hu,← he v hv,h]
  · intro v hv
    obtain ⟨u,hu,hx,_⟩ := active_conjugate f hk hp σ.symm v hv
    exact ⟨u,hu,f.value_injective (by rw [he,hx,σ.apply_symm_apply])⟩
  · intro u hu
    rw [he,hproj,map_mul,map_pow]
    rfl

theorem projected_rational (hk : LinearMap.ker π = f.W c) (hp : Frame.RationalProjection π)
    (n : ℕ) (j : Fin d) : ∃ q : ℚ, algebraMap ℚ K q = f.projectedValue π c n j := by
  let := f.galois
  exact (IsGalois.mem_range_algebraMap_iff_fixed _).mpr (projected_fixed f hk hp n j)

theorem shift_rational (hk : LinearMap.ker π = f.W c) (hp : Frame.RationalProjection π)
    (z : ℕ → Fin k → ℤ) (n : ℕ) (j : Fin d) : ∃ q : ℚ,
      algebraMap ℚ K q = f.shift π c z n j := by
  let := f.galois
  apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro σ
  let x := fun i => (z (f.M*n+c) i : K)
  have he : σ ∘ x = x := by funext i; simp [x]
  have h := rational_commutes hp σ x
  rw [he] at h
  rw [LocalFrame.shift,Pi.sub_apply,map_sub,projected_fixed f hk hp n j σ]
  exact congrArg (· - f.projectedValue π c n j) (congrFun h.symm j)

def rationalShift (hk : LinearMap.ker π = f.W c) (hp : Frame.RationalProjection π)
    (z : ℕ → Fin k → ℤ) (n : ℕ) (j : Fin d) :=
  (shift_rational f hk hp z n j).choose

theorem rationalShift_eq (hk : LinearMap.ker π = f.W c) (hp : Frame.RationalProjection π)
    (z : ℕ → Fin k → ℤ) (n : ℕ) (j : Fin d) :
    algebraMap ℚ K (rationalShift f hk hp z n j) = f.shift π c z n j :=
  (shift_rational f hk hp z n j).choose_spec

end RPH.LocalProjection
