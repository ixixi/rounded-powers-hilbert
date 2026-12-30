module

public import RPH.Survivors
public import RPH.ProjectionChange
public import RPH.ClassificationLink

@[expose] public section


/-! Reduce all the quotients in SmallFibres to explicit sums of powers
on the character lattice of a single algebraic integer. -/
noncomputable section
open scoped Classical
open Polynomial
namespace RPH.SmallPower
open Survivors Conjugate
variable {k h s : ℕ} {K : Type} [Field K] [NumberField K]

/-- A generic-fibre problem with no rounding data or projection. The cases
are the independent, constant-product, and reciprocal-pair lattices. -/
def PowerRegular (ι : K →ₐ[ℚ] ℂ) (β : K) : Prop :=
  ∀ s, s = conjugateRank ι β → ∀ d, 0 < d → d < s →
  ∀ w : (minpoly ℚ β).rootSet K → Fin s → ℤ, Lattice (fun γ => γ.val) w →
  ∀ r u N : ℕ, 0 < u → 0 < N →
    RegularMap (sums d (fun γ : (minpoly ℚ β).rootSet K =>
      algebraMap ℂ (Functions s ℂ) (ι (γ.val^r)) * character N (u • w γ)))

theorem small_fibres {X : ℝ} (f : Frame (consecutive X k) K)
    (hX : 1 < X) (hk : 0 < k) {x : K} (he : f.incl x = X)
    (hi : IsIntegral ℤ x) (hh : h = Rank.collapse f.incl x)
    (hM : h ∣ f.M) (hreg : PowerRegular f.incl (x^h)) : f.SmallFibres h f.s := by
  have hp : 0 < h := Nat.pos_of_dvd_of_pos hM f.pos
  have hx : 1 < ‖f.incl x‖ := by
    rw [he, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact hX
  have hs : f.s = conjugateRank f.incl (x^h) := by
    rw [hh] at hp hM ⊢
    exact f.rank_link hX hk he hi hp hM
  intro c _ hlt d π hπ _ hker N hN
  let u := h / Nat.gcd h c
  have hu : 0 < u := Nat.div_pos (Nat.le_of_dvd hp (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left c hp)
  have hpk := pick_kernel f hx he hi hh hM hu (c := c) rfl
  apply ProjectionChange.regular f (pick k hu) π (pick_surj _ _) hπ (hpk.trans hker.symm)
  obtain ⟨r,w,_,hw,heq,_⟩ := survivors f hX hk he hi hh hM hu (c := c) rfl
  rw [heq]
  by_cases hd : 0 < k/u
  · exact hreg _ hs _ hd hlt w hw r u N hu hN
  · have : IsEmpty (Fin (k/u)) := ⟨fun i => hd (Nat.zero_lt_of_lt i.isLt)⟩
    exact regularMap_empty _

theorem threshold {X : ℝ} (hX : 1 < X) (ha : IsAlgebraic ℚ X) (hk : 0 < k) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (f : Frame (consecutive X k) L)
      (x : L), f.incl x = X ∧
      (0 < Rank.collapse f.incl x → 2 * Rank.collapse f.incl x ∣ f.M) ∧
      ((IsIntegral ℤ x → 0 < Rank.collapse f.incl x →
        PowerRegular f.incl (x^Rank.collapse f.incl x)) →
        (f.Good → RationalRoots (consecutive X k)) →
        ∀ z, BoundedRounding (consecutive X k) z →
          (BelowThreshold f.incl x k ↔ PolyUH ℚ z) ∧
          (PolyUH ℚ z ↔ Uniform (consecutive X k)) ∧
          (Uniform (consecutive X k) → AllPolyUH z)) := by
  obtain ⟨L,_,_,f,x,he,hd,h⟩ := Frame.threshold_by_rational hX ha hk
  refine ⟨L,inferInstance,inferInstance,f,x,he,hd,fun hf => h (fun hi hp => ?_)⟩
  exact small_fibres f hX hk he hi rfl ((dvd_mul_left _ _).trans (hd hp)) (hf hi hp)

end RPH.SmallPower
