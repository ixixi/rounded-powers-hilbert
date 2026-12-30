module

public import RPH.GroupComparison
public import RPH.Joint

@[expose] public section


/-! Feed the comparison via based loops into the moving-height argument. -/
noncomputable section
open Polynomial RPH.Groups RPH.Bounds Filter Height RPH.Joint
open scoped Classical
namespace RPH.GroupComparison

variable {I : Type} [Fintype I] {k : ℕ} {x : ℝ}

theorem uniform_entry [Nonempty I] {a : Fin k → ℝ} (U : Uniform a)
    (d : I → ℕ) (hd : ∀ i, 2 ≤ d i ∧ d i ≤ k) (c : Coeff)
    (hc : ∀ i t, c (d i) t ≠ 0) (B : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ m : ℕ in atTop, ∀ (b : Coeff) (u : I → ℤ), Distinct d u →
      (∀ t, logHeight₁ (entry d b u t) ≤ B + ε*m) →
      Direct d (fun i => specialize (factors d hd c b u i) (floorSeq a m)) := by
  let T := template d hd c
  obtain ⟨A,hA,hH⟩ := height_bound T
  obtain ⟨δ,hδ,N,_,hN⟩ := U 1 (deg T + 1) le_rfl (Nat.succ_pos _)
  let ε := δ/2/(A+1)
  have he : 0 < ε := by unfold ε; positivity
  refine ⟨ε,he,?_⟩
  filter_upwards [eventually_ge_atTop N,
    eventual_linear_bound (A*(max B 0 + 1) + logDisc ℚ) (half_pos hδ)] with m hm hl
  intro b u hu hb
  let F := ∏ i, factors d hd c b u i
  have hT : applyAt T (entry d b u) = F := instantiate _ _ _ _ _
  have hdg : totalDegree F ≤ deg T := hT ▸ degree_bound T (entry d b u)
  have h0 : 0 ≤ max B 0 + ε*m := add_nonneg (le_max_right _ _) (by positivity)
  have hh := hH ℚ (entry d b u) _ h0 (fun t =>
    (hb t).trans (add_le_add_left (le_max_left B 0) _))
  rw [hT,Module.finrank_self,Nat.cast_one,div_one] at hh
  have hl' : (A+1) * (ε*m) = δ/2*m := by
    rw [← mul_assoc,show (A+1)*ε = δ/2 from mul_div_cancel₀ _ (by positivity)]
  refine specialized d hd c b u hc hu _ (hN m hm _ ℚ F
    ⟨by simp,positive_degree _ _ _ _ _,natDegree_le_totalDegree F,hdg.trans (Nat.le_succ _),
      by rw [generic,Polynomial.map_prod]; exact (direct d hd c b u hc hu).separable⟩ ?_)
  rw [cost,logError_floor]
  linarith [show 0 ≤ ε*m by positivity]

theorem simultaneous [Nonempty I] (U : Uniform (consecutive x k))
    (d : I → ℕ) (hd : ∀ i, 2 ≤ d i ∧ d i ≤ k) (c : Coeff) (hc : ∀ i a, c (d i) a ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ m : ℕ in atTop, ∀ (v : Coeff) (u : I → ℤ), Distinct d u →
      (∀ i a, |(v (d i) a:ℝ) - (c (d i) a:ℝ)*(x^m)^(a.val+1)| ≤ Real.exp (ε*m)) →
      (∀ i, |(u i:ℝ)| ≤ Real.exp (ε*m)) →
      Direct d (fun i => rationalFamily (offset (v (d i)) (u i))) := by
  obtain ⟨B,hB⟩ := entries_bound d c
  obtain ⟨ε,he,hN⟩ := uniform_entry U d hd c hc B
  refine ⟨ε,he,?_⟩
  filter_upwards [hN] with m hm
  intro v u hu hv hb
  have h := hm (correction x m c v) u hu (hB x m ε he v u hv hb)
  simp only [corrected] at h
  exact h

end RPH.GroupComparison
