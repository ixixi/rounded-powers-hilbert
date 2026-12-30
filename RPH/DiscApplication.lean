module

public import RPH.DiscFamily

@[expose] public section


/-! The discriminant application of a fixed-polynomial theorem. -/

noncomputable section
open Filter RPH.Groups RPH.SimplePrime RPH.Main RPH.Series RPH.VojtaUse
open scoped Classical Topology
namespace RPH.Disc

variable {d : ℕ} {x : ℝ} {c : Fin d → ℤ} {v : ℕ → Fin d → ℤ}

/-- This reduction only uses the fixed geometrically irreducible case
of the prime estimate at the unperturbed tuple of floors. -/
theorem from_fixed (hd : 2 ≤ d) (hx : 1 < x) (hc : ∀ i, c i ≠ 0)
    (hs : disc c ≠ 0) (hv : Rounded x c v) (hu : Uniform (consecutive x d))
    (hp : ∀ G : MvPolynomial (Fin d) ℤ,
      (∀ (K : Type) [Field K] [CharZero K], Irreducible (MvPolynomial.map (algebraMap ℤ K) G)) →
      let y m := MvPolynomial.eval (floorSeq (consecutive x d) m) G
      Sublinear id (fun m => logR1 (y m) - Real.log |(y m : ℝ)|)) :
    Formula v ((d*(d-1):ℕ) * Real.log x) := by
  have hd' : 0 < d := by omega
  obtain ⟨hn,hl⟩ := disc_growth hd' hx hv hs
  apply family_transfer hd' (rounded_action hu hd' hc hv) hn hl
  obtain ⟨b,hb,he⟩ := shifts hv
  have h (a) := hp (shifted c a) (fun _ _ _ => geometric_shift hd c a hc)
  have hf := finite_choice hb h
  unfold Sublinear at hf ⊢
  refine hf.congr' (Eventually.of_forall fun m => ?_)
  dsimp only
  rw [eval_shifted,← funext (he m)]

/-- The two limiting quintics have nonzero discriminant, and each of the
two leading terms is exactly twenty times the growth rate of the base. -/
theorem quintic_case
    (h : ∀ a : Fin 5 → ℤ, (∀ i, a i ≠ 0) → disc a ≠ 0 →
      Formula (rounded (3/2) a) (((5*(5-1):ℕ):ℝ) * Real.log (3/2))) :
    Formula (fun m i => ⌊((3:ℝ)/2)^((i.val+1)*m)⌋ : ℕ → Fin 5 → ℤ)
        (20 * Real.log (3/2)) ∧
    Formula (fun m i => ⌊(splitFive i:ℝ)*((3:ℝ)/2)^((i.val+1)*m)⌋)
        (20 * Real.log (3/2)) := by
  have h₁ := h (fun _ => 1) (by simp) geometric_five
  have h₂ := h splitFive (by decide) split_five
  have h20 : ((5 * (5-1) : ℕ) : ℝ) = 20 := by norm_num
  rw [h20] at h₁ h₂
  have e : rounded (3/2) (fun _ : Fin 5 => 1) =
      fun m i => ⌊((3:ℝ)/2)^((i.val+1)*m)⌋ := by
    funext m i
    simp only [rounded,pow_mul,Int.cast_one,one_mul]
  have e' : rounded (3/2) splitFive =
      fun m i => ⌊(splitFive i:ℝ)*((3:ℝ)/2)^((i.val+1)*m)⌋ := by
    funext m i
    simp only [rounded,pow_mul]
  rw [← e,← e']
  exact ⟨h₁,h₂⟩

end RPH.Disc
