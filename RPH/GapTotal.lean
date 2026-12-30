module

public import RPH.GapArch
public import RPH.GapFinite

@[expose] public section


/-! The sum of local weights, including the finite-place correction. -/
noncomputable section
open NumberField Finset RPH.Moving RPH.Weighted RPH.Projection
open scoped Classical
namespace RPH.SimplePrime.Gap

variable {K : Type} [Field K] [NumberField K] {x : K} {β : ℝ}
    {k c p : ℕ} {a : ℕ → Fin k → ℝ} (f : LocalFrame a K)
    (P : Split (f.W c) p 0)

theorem scale_sum (S : Finset (FinitePlace K)) (r : ℝ) :
    ∑ v : InfinitePlace K, scale f (S := S) (.inl v) r = f.M * r := by
  change ∑ v : InfinitePlace K, (f.M : ℝ) * ((v.mult : ℝ) * r / Module.finrank ℚ K) = _
  rw [← mul_sum,← sum_div,← sum_mul,← Nat.cast_sum,InfinitePlace.sum_mult_eq]
  have hd : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  field_simp

theorem total_eq [IsGalois ℚ K] (he : f.incl x = (β : ℂ)) (ht : Main.Pisot β ∨ Main.Salem β)
    (hr : 2 < Main.threshold_rank β) {w : Roots x → Fin f.s → ℤ}
    (hw : ∀ i, f.value (w i) = i.val ^ f.M) (b₁ b₂ : ℤ)
    (hb : Main.Pisot β → (b₁ = 0 ∨ b₁ = -1) ∧ (b₂ = 0 ∨ b₂ = -1))
    (S : Finset (FinitePlace K)) (hS : Weighted.Admissible f S) :
    Weighted.total f P S (H x w c b₁ b₂) = f.M * slope f.incl x β b₁ b₂ := by
  rw [total,Fintype.sum_sum_type]
  simp_rw [theta_arch f P he ht hr hw b₁ b₂,theta_finite f P he ht hr hw b₁ b₂ hb]
  rw [scale_sum]
  by_cases hs : Main.Salem β
  · simp [archSlope,slope,hs,rho_salem he hs hr,scale_zero]
  by_cases h₁ : b₁ = 0
  · by_cases h₂ : b₂ = 0
    · simp only [hs,h₁,h₂,ne_eq,not_true_eq_false,or_self,ite_false,archSlope,slope,ite_true]
      rw [delta_admissible f hw hS]
      simp only [scale,weight,Sum.elim_inr,one_mul,← mul_sum,← sum_div,sum_neg_distrib]
      ring
    · simp [hs,h₁,h₂,archSlope,slope,scale_zero]
  · simp [hs,h₁,archSlope,slope,scale_zero]

end RPH.SimplePrime.Gap
