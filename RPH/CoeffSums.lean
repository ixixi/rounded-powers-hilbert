module

public import RPH.CoeffOrbit
public import RPH.CharacterChange

@[expose] public section


/-! The projected map as a sum of one term per conjugate and degree. -/
noncomputable section
open scoped Classical
open Finset Polynomial
namespace RPH.Coeff
open Survivors Coordinate
variable {k J c h d s q : ℕ} {X : ℝ} {A : Fin J → Fin k → ℝ}
  {K : Type} [Field K] [NumberField K]
  {π : (Fin k → K) →ₗ[K] (Fin d → K)}

def family {I : Type} [Fintype I] (w : I → Fin s → ℤ)
    (B : Fin J → I → Fin d → ℂ) (N : ℕ) (i : Fin d) : F s :=
  ∑ γ, ∑ j, algebraMap ℂ (F s) (B j γ i) * character 1 (w γ) ^ (N * (j.val+1))

namespace Data
variable (D : Data X A K)

theorem formula {p : ℚ[X]} (hp : D.x^h ∈ p.rootSet K)
    (hm : D.f.M = h*q)
    (w : p.rootSet K → Fin D.f.s → ℤ) (hw : ∀ i, D.f.value (w i) = i.val ^ q)
    (τ : p.rootSet K → (K ≃ₐ[ℚ] K)) (ht : ∀ i, τ i (D.x^h) = i.val)
    (hinj : ∀ n : ℕ, 0 < n → Function.Injective (fun i : p.rootSet K => i.val^n))
    (hr : Frame.RationalProjection π) (hk : LinearMap.ker π = D.frame.W c)
    (N : ℕ) :
    D.frame.pullback π c N =
      family w (fun j γ => D.f.incl ∘ τ γ ∘ π (D.coefficient c j)) N := by
  let V : (p.rootSet K) × Fin J → Fin D.f.s → ℤ :=
    fun t => (t.2.val+1) • w t.1
  have hv (γ) (j : Fin J) : D.f.value (V (γ,j)) = τ γ (D.monomial j) := by
    dsimp only [V,monomial]
    rw [D.f.value_pow,hw,← ht,← map_pow,← map_pow,hm,← pow_mul,← pow_mul,← pow_mul,
      mul_comm (j.val+1),mul_assoc]
  have hq : 0 < q := Nat.pos_of_dvd_of_pos
    (show q ∣ D.f.M from hm ▸ dvd_mul_left _ _) D.f.pos
  have hi : Function.Injective V := by
    rintro ⟨γ,j⟩ ⟨δ,k⟩ he
    have hh := congrArg D.f.value he
    rw [hv,hv] at hh
    have he' : j = k := D.orbit (σ := (τ γ).trans (τ δ).symm)
      (by change (τ δ).symm (τ γ _) = _; rw [hh,AlgEquiv.symm_apply_apply])
    subst k
    have hγ := congrArg D.f.value he
    simp only [V,D.f.value_pow,hw,← pow_mul] at hγ
    rw [hinj _ (Nat.mul_pos hq (Nat.succ_pos j.val)) hγ]
  have hsub : univ.image V ⊆ D.f.support := by
    intro u hu
    obtain ⟨⟨γ,j⟩,_,rfl⟩ := mem_image.mp hu
    obtain ⟨v,hv',he⟩ := D.covers (τ γ) j
    rwa [show V (γ,j) = v from D.f.value_injective ((hv γ j).trans he.symm)]
  have hz (v : Fin D.f.s → ℤ) (hv' : v ∉ univ.image V) : D.frame.projected π c v = 0 := by
    unfold LocalFrame.projected
    split
    · rename_i hg
      cases hg.choose with
      | inr => exact map_zero _
      | inl σ =>
        have H : D.seed c (σ (D.f.value v)) = 0 := by
          by_contra hn
          obtain ⟨j,hj⟩ := D.in_support hn
          let γ : p.rootSet K := ⟨σ.symm (D.x^h),rootSet_mapsTo σ.symm.toAlgHom hp⟩
          apply hv'
          refine mem_image.mpr ⟨(γ,j),mem_univ _,D.f.value_injective ?_⟩
          rw [hv,monomial,hm,← pow_mul,mul_comm (j.val+1),pow_mul,pow_mul,
            map_pow,map_pow,ht]
          change (σ.symm (D.x^h) ^ q) ^ (j.val+1) = D.f.value v
          rw [← map_pow,← map_pow,← pow_mul,← pow_mul,← mul_assoc,mul_comm (h*q),pow_mul,← hm]
          exact (congrArg σ.symm hj.symm).trans (σ.symm_apply_apply _)
        change π (σ.symm ∘ D.seed c (σ (D.f.value v))) = _
        rw [H,show σ.symm ∘ (0 : Fin k → K) = 0 by funext i; simp,map_zero]
    · rfl
  funext i
  rw [LocalFrame.pullback]
  change ∑ u ∈ D.f.support, algebraMap ℂ (F D.f.s) (D.f.incl (D.frame.projected π c u i)) *
    character N u = _
  rw [← sum_subset hsub, sum_image hi.injOn,Fintype.sum_prod_type]
  · refine sum_congr rfl fun γ _ => sum_congr rfl fun j _ => ?_
    have hg : grows D.frame.incl (.inl (τ γ).symm) (D.frame.value (V (γ,j))) := by
      change 1 < ‖D.f.incl ((τ γ).symm (D.f.value (V (γ,j))))‖
      rw [hv,AlgEquiv.symm_apply_apply]
      exact (D.grows_monomial j AlgEquiv.refl).mpr D.growth
    have hproj : D.frame.projected π c (V (γ,j)) = (τ γ) ∘ π (D.coefficient c j) := by
      rw [D.frame.projected_eq π c hk _ hg]
      change π (τ γ ∘ D.seed c ((τ γ).symm (D.f.value (V (γ,j))))) = _
      rw [hv,AlgEquiv.symm_apply_apply,D.seed_eq,Projection.rational_commutes hr]
    rw [hproj]
    congr 1
    change character N ((j.val+1) • w γ) = character 1 (w γ) ^ (N * (j.val+1))
    rw [character_nsmul,CharacterChange.power,pow_mul]
  · intro v _ h
    rw [hz v h,Pi.zero_apply,map_zero,map_zero,zero_mul]

end Data
end RPH.Coeff
