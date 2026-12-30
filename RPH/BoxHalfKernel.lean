module

public import RPH.BoxHalf
public import RPH.BoxKernel

@[expose] public section


/-! §6.2. The monomial dimensions and equation (19) for the actual kernel. -/
noncomputable section
open RPH.Laurent RPH.Box Module Filter Asymptotics
open scoped Topology
namespace RPH.BoxHalf
variable {s l L B : ℕ} {E J Ω : Type} [Field E]

theorem dimension_volume (E : Type) [Field E] (s l L : ℕ) :
    (fun B : ℕ => (finrank E (Space E (region s l L B)) : ℝ))
      =Θ[atTop] (fun B => (B : ℝ)^(s+l)) := by
  simp_rw [dimension]
  exact volume s l L

theorem dimension_strip_error (E : Type) [Field E] (hs : 0 < s) (hL : 0 < L) (l q : ℕ) :
    (fun B : ℕ => (finrank E (Space E (region s l L B)) : ℝ) -
      finrank E (Space E (region s l L (B-q))))
      =O[atTop] (fun B => (B : ℝ)^(s+l-1)) := by
  simp_rw [dimension]
  exact strip_error hs hL l q

variable [Fintype J] [Field Ω] [Algebra (FractionRing (RingOf E s l)) Ω]
  (D : Box.Data s l E J Ω)

theorem middle_bounds (hs : 0 < s) (hL : 0 < L) (hb : width (D.c L) ≤ B) :
    finrank E (Space E (region s l L (B-width (D.c L)))) ≤ finrank E (Space E (D.middle L B)) ∧
    finrank E (Space E (D.middle L B)) ≤ finrank E (Space E (region s l L B)) := by
  obtain ⟨μ,hμ⟩ := D.point_le L
  simp_rw [dimension]
  exact corrected_bounds (D.c L) hs hL hμ hb

theorem middle_error (hs : 0 < s) (hL : 0 < L) :
    (fun B : ℕ => (finrank E (Space E (region s l L B)) : ℝ) -
      finrank E (Space E (D.middle L B)))
      =O[atTop] (fun B => (B : ℝ)^(s+l-1)) := by
  obtain ⟨μ,hμ⟩ := D.point_le L
  simp_rw [dimension]
  exact corrected_error (D.c L) hs hL hμ

theorem middle_ratio (hs : 0 < s) (hL : 0 < L) :
    Tendsto (fun B => ((D.middle L B).card : ℝ) / (region s l L B).card) atTop (𝓝 1) := by
  obtain ⟨μ,hμ⟩ := D.point_le L
  exact ratio (D.c L) hs hL hμ

variable [Algebra E Ω] [IsScalarTower E (FractionRing (RingOf E s l)) Ω]

theorem kernel_error (hs : 0 < s) (hL : 0 < L) :
    (fun B : ℕ => (finrank E (Space E (region s l L B)) : ℝ) -
      finrank E (LinearMap.ker (D.projection L B)))
      =O[atTop] (fun B => (B : ℝ)^(s+l-1)) := by
  simp_rw [D.kernel_rank hs hL, ← dimension E (D.middle L _)]
  exact middle_error D hs hL

theorem dimension_ratio (hs : 0 < s) (hL : 0 < L) :
    Tendsto (fun B => (finrank E (LinearMap.ker (D.projection L B)) : ℝ) /
      finrank E (Space E (region s l L B))) atTop (𝓝 1) := by
  simp_rw [D.kernel_rank hs hL, dimension]
  exact middle_ratio D hs hL

end RPH.BoxHalf
