module

public import RPH.GapScale
public import RPH.GapSupport

@[expose] public section


/-! Weights of the trace gap at the infinite places. -/
noncomputable section
open NumberField Finset RPH.Moving RPH.Weighted RPH.Laurent
open RPH.GenericWeights RPH.Projection
open scoped Classical
namespace RPH.SimplePrime.Gap

variable {K : Type} [Field K] [NumberField K] {x : K} {β : ℝ}
    {k c p : ℕ} {a : ℕ → Fin k → ℝ} (f : LocalFrame a K)
    (P : Split (f.W c) p 0) {S : Finset (FinitePlace K)}

def archSlope (s : K →ₐ[ℚ] ℂ) (x : K) (β : ℝ) (b₁ : ℤ) : ℝ :=
  if b₁ ≠ 0 then Real.log β else Real.log (β * rho s x)

variable [IsGalois ℚ K] (he : f.incl x = (β : ℂ)) (ht : Main.Pisot β ∨ Main.Salem β)
    (hr : 2 < Main.threshold_rank β) {w : Roots x → Fin f.s → ℤ}
    (hw : ∀ i, f.value (w i) = i.val ^ f.M) (b₁ b₂ : ℤ)

include he ht hr hw in
theorem theta_arch
    (v : InfinitePlace K) :
    theta f P (S := S) (.inl v) (H x w c b₁ b₂) =
      scale f (S := S) (.inl v) (archSlope f.incl x β b₁) := by
  let V : Moving.Place S := .inl v
  have hβ : 0 < β := zero_lt_one.trans (base_gt ht)
  have hρ := rho_pos he ht hr
  refine theta_of_max f P V _ ?_ ?_
  · intro u hu
    rcases mem_cases x w c b₁ b₂ hu with ⟨rfl,_⟩ | ⟨i,rfl,h⟩ | ⟨i,j,hij,rfl⟩
    · rw [map_zero,← scale_zero f V]
      apply scale_mono
      unfold archSlope
      split
      · exact (Real.log_pos (base_gt ht)).le
      · exact (pair_log_pos he ht hr).le
    · rw [weight_one f V hw,archSlope,ite_eq_left h]
      exact scale_mono f V (single_arch_le he ht hr v i)
    · rw [weight_two f V hw]
      apply scale_mono
      apply (pair_arch_le he ht hr v i j hij).trans
      unfold archSlope
      split
      · exact Real.log_le_log (mul_pos hβ hρ) (mul_le_of_le_one_right hβ.le (rho_le he ht hr))
      · exact le_rfl
  obtain ⟨i,j,hij,hne,hi,hj,_⟩ := arch_pair he ht hr v
  by_cases hb : b₁ ≠ 0
  · refine ⟨_,single_mem f he ht hr hw c b₁ b₂ hb i,?_⟩
    rw [weight_one f V hw,archSlope,ite_eq_left hb,← hi]
    rfl
  · refine ⟨_,pair_mem f he ht hr hw c b₁ b₂ hij hne,?_⟩
    rw [weight_two f V hw,archSlope,ite_eq_right hb,Real.log_mul hβ.ne' hρ.ne',← hi,← hj]
    rfl

end RPH.SimplePrime.Gap
