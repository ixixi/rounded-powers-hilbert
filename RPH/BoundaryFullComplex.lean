module

public import RPH.BoundaryFullMap

@[expose] public section


/-! The translated image from the infinite subsequence, with an actual
finite extension of complex function fields and its degree bound. -/
noncomputable section
open scoped Classical
open RPH.Covers IntermediateField
namespace RPH.BoundaryFull
open Boundary
variable {k r h : ℕ} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {X : ℝ} {x : K} {z : ℕ → Fin k → ℤ}

theorem rank_positive (s : K →ₐ[ℚ] ℂ) (hX : 1 < X)
    (he : s x = X) (hm : IsLeast {n | Exceptional s x n} h)
    (hr : r = conjugateRank s (x^h)) : 0 < r := by
  have hx : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at he
    have : (0 : ℝ) = X := by exact_mod_cast he
    linarith
  obtain ⟨hp,hi,hd⟩ := (exceptional_iff s hx h).mp hm.1
  have hc := Nat.pos_of_dvd_of_pos hd hp
  have hh := hm.unique (least_exceptional s hx hi hc)
  obtain ⟨g,hg,_,hM⟩ := Frame.exists_with_lift s (consecutive X 1)
    (fun i => x ^ (i.val+1)) (by simp [consecutive,he]) (fun _ => pow_ne_zero _ hx) hp
  subst s
  rw [hr,hh,← g.rank_link hX (by decide) he hi hc (dvd_trans hd hM)]
  exact g.rank_pos (by decide) (fun i => one_lt_pow₀ hX (Nat.succ_ne_zero _))

theorem complex_threshold (s : K →ₐ[ℚ] ℂ) (hX : 1 < X)
    (he : s x = X) (hm : IsLeast {n | Exceptional s x n} h)
    (hr : r = conjugateRank s (x^h)) (le : r ≤ k) (hz : BoundedRounding (consecutive X k) z) :
    ∃ (f : Frame (consecutive X r) K) (b : Fin r → K) (T : Set (Fin k → ℚ)),
      f.incl = s ∧ f.s = r ∧ GeometricThin ℚ T ∧
      AlgebraicIndependent ℂ (translated f b) ∧
      (let B := adjoin ℂ (Set.range (translated f b))
       FiniteDimensional B (Coordinate.F f.s) ∧
       2 ^ r ∣ Module.finrank B (Coordinate.F f.s) ∧
       2 ^ r ≤ Module.finrank B (Coordinate.F f.s) ∧
       2 ≤ Module.finrank B (Coordinate.F f.s)) ∧
      {n | Occurs f h le x b z n ∧ coords ℚ (z (2*h*n)) ∈ T}.Infinite ∧
      {m | coords ℚ (z m) ∈ T}.Infinite := by
  have hp := rank_positive s hX he hm hr
  obtain ⟨f,b,T,hf,hs,hT,hdeg,hsub,hall⟩ := Boundary.threshold s hX he hm hr le hz
  subst s
  have ha := translated_dominant f hX hp he hm hr hs b
  obtain ⟨hfin,hd,hbound⟩ := hdeg ha
  have hpow : 2 ^ f.s = 2 ^ r := by rw [hs]
  rw [hpow] at hd hbound
  have h2 : 2 ≤ 2 ^ r := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) hp
  exact ⟨f,b,T,rfl,hs,hT,ha,⟨hfin,hd,hbound,h2.trans hbound⟩,hsub,hall⟩

end RPH.BoundaryFull
