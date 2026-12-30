module

public import RPH.EdgeQuartic
public import RPH.EdgeField
public import RPH.EdgeResult

@[expose] public section


/-! The four conjugates of the Salem example and its threshold. -/
noncomputable section
open Polynomial
open scoped Classical ComplexConjugate
namespace RPH.Edge

theorem lower_circle (z : ℂ) (hz : z^2 - (lower:ℂ)*z + 1 = 0) : ‖z‖ = 1 := by
  have hn : conj z ≠ z := by
    intro he
    obtain ⟨r,rfl⟩ := Complex.conj_eq_iff_real.mp he
    exact lower_no_real r (by exact_mod_cast hz)
  have hc := congrArg (starRingEnd ℂ) hz
  rw [map_add,map_sub,map_pow,map_mul,Complex.conj_ofReal,map_one,map_zero] at hc
  have he : (conj z - z)*(conj z + z - (lower:ℂ)) = 0 := by
    linear_combination hc - hz
  have hs := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hn)
  have hm : z * conj z = 1 := by linear_combination z * hs - hz
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq] at hm
  have hh : ‖z‖^2 = 1 := by exact_mod_cast hm
  nlinarith [norm_nonneg z]

theorem quartic_conjugates (z : ℂ) (hz : aeval z (quartic ℚ) = 0) :
    z = (largest:ℂ) ∨ z = (largest:ℂ)⁻¹ ∨ ‖z‖ = 1 := by
  simp only [quartic,map_add,map_sub,map_pow,map_neg,map_one,aeval_X] at hz
  have hs : (upper:ℂ) + lower = 1 := by exact_mod_cast trace_sum
  have hp : (upper:ℂ) * lower = -3 := by exact_mod_cast trace_product
  have h : (z^2 - (upper:ℂ)*z + 1)*(z^2 - (lower:ℂ)*z + 1) = 0 := by
    linear_combination hz - (z^3+z) * hs + z^2 * hp
  rcases mul_eq_zero.mp h with h|h
  · have he : (largest:ℂ) + (largest:ℂ)⁻¹ = upper := by exact_mod_cast largest_trace
    have hn : (largest:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans largest_gt).ne'
    have hh : (z-(largest:ℂ))*(z-(largest:ℂ)⁻¹) = 0 := by
      linear_combination h - z*he + mul_inv_cancel₀ hn
    rcases mul_eq_zero.mp hh with hh|hh
    · exact .inl (sub_eq_zero.mp hh)
    · exact .inr (.inl (sub_eq_zero.mp hh))
  · exact .inr (.inr (lower_circle z h))

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable {s : K →ₐ[ℚ] ℂ} {x : K}

theorem salem_type (he : s x = largest) :
    Small s x ∧ Circle s x ∧ (minpoly ℚ x).natDegree = 4 := by
  have hm := (lift_minpoly he).trans quartic_minpoly
  have hd := (congrArg natDegree hm).trans (quartic_shape ℚ).2
  have hall (σ : K ≃ₐ[ℚ] K) (hne : σ x ≠ x) :
      s (σ x) = (largest:ℂ)⁻¹ ∨ ‖s (σ x)‖ = 1 := by
    have hh : s (σ x) ∈ (minpoly ℚ x).rootSet ℂ :=
      rootSet_mapsTo s (rootSet_mapsTo σ.toAlgHom (principal x).property)
    rw [hm] at hh
    exact (quartic_conjugates _ (aeval_eq_zero_of_mem_rootSet hh)).resolve_left
      fun h => hne (s.injective (h.trans he.symm))
  refine ⟨fun σ hne => ?_,?_,hd⟩
  · rcases hall σ hne with h|h
    · rw [h,norm_inv,← he]
      exact (inv_lt_one_of_one_lt₀ (lift_norm he largest_gt)).le
    · exact h.le
  · by_contra hn
    have eq (j : (minpoly ℚ x).rootSet K) (hj : j ≠ principal x) :
        s j.val = (largest:ℂ)⁻¹ := by
      obtain ⟨σ,hσ⟩ := conjugate x j
      rw [hσ]
      exact (hall σ (fun e => hj (Subtype.ext (hσ.trans e)))).resolve_right
        (fun h => hn ⟨σ,h⟩)
    let f : (minpoly ℚ x).rootSet K → Bool := fun j => decide (j = principal x)
    have hi : Function.Injective f := by
      intro i j h
      by_cases h₁ : i = principal x
      · subst i; symm; simpa [f] using h
      by_cases h₂ : j = principal x
      · simp [f,h₁,h₂] at h
      exact Subtype.ext (s.injective ((eq i h₁).trans (eq j h₂).symm))
    have h := Fintype.card_le_of_injective f hi
    rw [card_roots,hd,Fintype.card_bool] at h
    omega

theorem salem : Threshold largest 1 2 := by
  refine ⟨largest_gt,(largest_integral.tower_top (A := ℚ)).isAlgebraic,?_⟩
  intro K _ _ _ s x he
  obtain ⟨hs,hc,hd⟩ := salem_type he
  refine ⟨⟨?_,fun _ hn => hn.1⟩,?_⟩
  · exact ⟨by decide,((lift_integral he).mpr largest_integral).pow _,
      by simpa only [Small,pow_one] using hs⟩
  · unfold Circle at hc
    simp only [pow_one,conjugateRank,ite_eq_left hc,hd]

theorem salem_boundary : Success largest 1 ∧ Failure largest 2 := salem.two

end RPH.Edge
