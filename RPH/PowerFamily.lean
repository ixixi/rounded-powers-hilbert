module

public import RPH.ChartLog

@[expose] public section


/-! Infinite threshold for an arbitrary finite set of distinct positive
exponents. The lift and progression are chosen before the rounding. -/
noncomputable section
namespace RPH
open Covers
variable {k : ℕ} {X : ℝ} {K : Type} [Field K] [NumberField K]
    (D : Fin k → ℕ)

def powerTuple (X : ℝ) (D : Fin k → ℕ) : Fin k → ℝ := fun i => X ^ D i

namespace Frame
variable (f : Frame (powerTuple X D) K)

theorem power_differences (hX : 1 < X) (hD : ∀ i, 0 < D i)
    (hi : Function.Injective D) {x : K} (he : f.incl x = X)
    (h : ¬ ∃ n, Exceptional f.incl x n) (c : ℕ) : f.W c = ⊤ := by
  have hx : 1 < ‖f.incl x‖ := by
    rw [he, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact hX
  have hn : x ≠ 0 := by
    rintro rfl
    rw [map_zero, norm_zero] at hx
    linarith
  unfold W
  have hb : f.b = fun i => x ^ (D i) := by
    funext i
    apply f.incl.injective
    simp [f.lift,he,powerTuple]
  rw [hb]
  by_cases ha : IsIntegral ℤ x
  · have hc : Rank.collapse f.incl x = 0 := by
      by_contra h0
      exact h ⟨_,(least_exceptional _ hn ha (Nat.pos_of_ne_zero h0)).1⟩
    exact Rank.infinite_quotient _ hx hc f.pos c D hD hi
  have hni : ¬IsIntegral ℤ X := by
    intro hx
    apply ha
    apply (isIntegral_algHom_iff (f.incl.restrictScalars ℤ) f.incl.injective).mp
    change IsIntegral ℤ (f.incl x)
    rw [he]
    exact (isIntegral_algebraMap_iff (A := ℝ)).mpr hx
  exact differences_full _ _ (powerTuple X D) (by simp [powerTuple,he])
    (fun i => one_lt_pow₀ hX (hD i).ne')
    (fun _ _ h => hi ((pow_right_strictMono₀ hX).injective h))
    (fun i h => hni (IsIntegral.of_pow (hD i) h)) f.pos c

theorem power_good (hX : 1 < X) (hD : ∀ i, 0 < D i)
    (hi : Function.Injective D) {x : K} (he : f.incl x = X)
    (h : ¬ ∃ n, Exceptional f.incl x n) : f.Good := by
  intro c _ d π hπ _ hk
  apply geometric_of_full π hπ hk
  exact f.power_differences D hX hD hi he h c

end Frame

namespace LogCriteria
open RPH.Series RPH.ModelHeight RPH.VojtaUse

theorem power_tuple (hp : BranchPurity) (hc : Splitting.Comparison)
    (hs : OAI.NumberTheory.Vojta.Setup) (hv : Truncated)
    (hX : 1 < X) (ha : IsAlgebraic ℚ X) (hD : ∀ i, 0 < D i)
    (hi : Function.Injective D) {n : ℕ} (hn : 0 < n) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (f : Frame (powerTuple X D) L)
      (x : L), f.incl x = X ∧ n ∣ f.M ∧
      ((¬ ∃ m, Exceptional f.incl x m) → BranchLogSections f.localFrame →
       Uniform (powerTuple X D) ∧ ∀ u, BoundedRounding (powerTuple X D) u → AllUH u) := by
  obtain ⟨L,_,_,_,s,b,hb⟩ := Frame.field_of_algebraic (k := 1) (fun _ => X) (fun _ => ha)
  let x := b 0
  have he : s x = X := hb 0
  have hx : x ≠ 0 := by
    intro h
    rw [h,map_zero] at he
    have : (0 : ℝ) = X := by exact_mod_cast he
    linarith
  obtain ⟨f,hf,_,hm⟩ := Frame.exists_with_lift s (powerTuple X D) (fun i => x ^ D i)
    (by simp [powerTuple,he]) (fun _ => pow_ne_zero _ hx) hn
  subst s
  refine ⟨L,inferInstance,inferInstance,f,x,he,hm,fun h hb => ?_⟩
  have hg := f.power_good D hX hD hi he h
  exact ⟨uniform hp hc hs hv f hg hb,
    fun _ hu => (tuple hp hc hs hv f hb hu).2.1.mp ((tuple hp hc hs hv f hb hu).1.mp hg)⟩

end LogCriteria
end RPH

