module

public import RPH.GapScale
public import RPH.GapSupport
public import RPH.GapConjugates

@[expose] public section


/-! Weights of the trace gap at the finite places. -/
noncomputable section
open NumberField Finset RPH.Moving RPH.Weighted RPH.Laurent
open RPH.GenericWeights RPH.Projection
open scoped Classical
namespace RPH.SimplePrime.Gap

variable {K : Type} [Field K] [NumberField K] {x : K} {β : ℝ}
    {k c p : ℕ} {a : ℕ → Fin k → ℝ} (f : LocalFrame a K)
    (P : Split (f.W c) p 0) {S : Finset (FinitePlace K)}

variable [IsGalois ℚ K] (he : f.incl x = (β : ℂ)) (ht : Main.Pisot β ∨ Main.Salem β)
    (hr : 2 < Main.threshold_rank β) {w : Roots x → Fin f.s → ℤ}
    (hw : ∀ i, f.value (w i) = i.val ^ f.M) (b₁ b₂ : ℤ)

include he ht hr hw in
theorem theta_finite
    (hb : Main.Pisot β → (b₁ = 0 ∨ b₁ = -1) ∧ (b₂ = 0 ∨ b₂ = -1)) (v : ↥S) :
    theta f P (S := S) (.inr v) (H x w c b₁ b₂) =
      scale f (S := S) (.inr v) (if Main.Salem β ∨ b₁ ≠ 0 ∨ b₂ ≠ 0 then 0
        else -atDelta (fun i : Roots x => i.val) v.val) := by
  let V : Moving.Place S := .inr v
  have hn (i : Roots x) : Real.log (absolute V i.val) ≤ 0 :=
    Real.log_nonpos (v.val.val.nonneg _) (finite_integral_le (root_int (lifted_int he ht) i) v.val)
  split
  next h =>
    refine theta_of_max f P V _ ?_ ?_
    · intro u hu
      rcases mem_cases x w c b₁ b₂ hu with ⟨rfl,_⟩ | ⟨i,rfl,_⟩ | ⟨i,j,_,rfl⟩
      · exact le_of_eq (by rw [map_zero,scale_zero])
      · rw [weight_one f V hw]
        exact scale_mono f V (hn i)
      · rw [weight_two f V hw]
        exact scale_mono f V (add_nonpos (hn i) (hn j))
    by_cases hs : Main.Salem β
    · obtain ⟨i,j,hij,hne,_⟩ := arch_pair he ht hr (InfinitePlace.mk f.incl.toRingHom)
      refine ⟨_,pair_mem f he ht hr hw c b₁ b₂ hij hne,?_⟩
      rw [weight_two f V hw]
      change scale f V (Real.log (v.val.val i.val) + Real.log (v.val.val j.val)) = _
      rw [salem_finite he hs,salem_finite he hs,Real.log_one,zero_add]
    · have hp := ht.resolve_right hs
      have hh := h.resolve_left hs
      have hne : b₂ ≠ b₁ ^ 2 := by
        rcases hb hp with ⟨h₁|h₁,h₂|h₂⟩ <;> simp [h₁,h₂] at hh ⊢
      exact ⟨_,zero_mem f he ht hr hw c b₁ b₂ hp hne,by rw [map_zero,scale_zero]⟩
  next h =>
    push Not at h
    obtain ⟨hs,rfl,rfl⟩ := h
    have hp := ht.resolve_right hs
    let r := fun i : Roots x => -Real.log (absolute V i.val)
    refine theta_of_max f P V _ ?_ ?_
    · intro u hu
      rcases mem_cases x w c 0 0 hu with ⟨_,h⟩ | ⟨i,_,h⟩ | ⟨i,j,hij,rfl⟩
      · simp at h
      · exact (h rfl).elim
      rw [weight_two f V hw]
      apply scale_mono
      change _ ≤ -twoMin r
      simpa [r,add_comm] using neg_le_neg (twoMin_le r hij)
    obtain ⟨i,j,hij,e⟩ := twoMin_eq r (lt_trans (by decide : 1 < 2) (degree_gt he hr))
    refine ⟨_,pair_mem f he ht hr hw c 0 0 hij (pair_ne_one f he hr hp i j hij),?_⟩
    rw [weight_two f V hw]
    change _ = scale f V (-twoMin r)
    simp [e,r,add_comm]

end RPH.SimplePrime.Gap
