module

public import RPH.ConstantDescent
public import RPH.FrameChoice

@[expose] public section


/-! Necessity for all bounded roundings. At and above the finite
threshold no assumption on the smaller generic fibres is needed. -/

noncomputable section
namespace RPH.Frame
variable {k : ℕ} {K : Type} [Field K] [NumberField K]
    {a : Fin k → ℝ} (f : Frame a K) {z : ℕ → Fin k → ℤ}

theorem necessary_good (hz : BoundedRounding a z) (hu : PolyUH ℚ z) : f.Good :=
  f.necessary_from_image (Constants.image_thin f) hz hu

theorem bounded_failure (h : ¬f.Good) (hz : BoundedRounding a z) :
    ¬PolyUH ℚ z ∧ ¬Uniform a ∧
    ∃ T, PolyThin ℚ T ∧ {m | z m ∈ T}.Infinite := by
  have hh : ¬PolyUH ℚ z := mt (f.necessary_good hz) h
  refine ⟨hh, fun hu => hh (hu.avoid ℚ hz), ?_⟩
  unfold PolyUH at hh
  push Not at hh
  exact hh

variable [IsGalois ℚ K] {X : ℝ}

theorem threshold_necessary (s : K →ₐ[ℚ] ℂ) {x : K} (he : s x = X) (hX : 1 < X)
    (hk : 0 < k) (hz : BoundedRounding (consecutive X k) z)
    (hu : PolyUH ℚ z) : BelowThreshold s x k := by
  have hx : x ≠ 0 := by
    intro h
    rw [h, map_zero] at he
    have h₀ : (0 : ℝ) = X := by exact_mod_cast he
    linarith
  rw [below_iff s hx]
  intro hi hp
  obtain ⟨g, hg, -, hd⟩ := exists_with_lift s (consecutive X k) (fun i => x ^ (i.val+1))
    (by intro i; simp [he,consecutive]) (fun _ => pow_ne_zero _ hx) hp
  subst s
  rw [← g.rank_link hX hk he hi hp hd]
  apply lt_of_not_ge
  intro hle
  exact g.above hk (fun i => one_lt_pow₀ hX (Nat.succ_ne_zero _))
    (g.zero_difference hX he hi hd) hle (g.necessary_good hz hu)

theorem above_failure (s : K →ₐ[ℚ] ℂ) {x : K} (he : s x = X) (hX : 1 < X)
    (hk : 0 < k) {h : ℕ} (hm : IsLeast {n | Exceptional s x n} h)
    (hr : conjugateRank s (x ^ h) ≤ k) (hz : BoundedRounding (consecutive X k) z) :
    ¬PolyUH ℚ z ∧ ¬Uniform (consecutive X k) ∧
    ∃ T, PolyThin ℚ T ∧ {m | z m ∈ T}.Infinite := by
  have hn : ¬ PolyUH ℚ z :=
    fun hu => (not_lt.mpr hr) ((threshold_necessary s he hX hk hz hu) h hm)
  refine ⟨hn, fun hu => hn (hu.avoid ℚ hz), ?_⟩
  unfold PolyUH at hn
  push Not at hn
  exact hn

end RPH.Frame
