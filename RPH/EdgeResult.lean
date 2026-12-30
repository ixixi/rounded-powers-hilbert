module

public import RPH.GeometricConclusions

@[expose] public section


/-! Evaluation of the threshold in an arbitrary ambient Galois number field. -/
noncomputable section
open RPH.Covers RPH.Moving RPH.Series
namespace RPH.Edge

/-- The least positive exceptional exponent and its rank, independently of
the chosen normal overfield and lift. -/
structure Threshold (a : ℝ) (h r : ℕ) : Prop where
  large : 1 < a
  algebraic : IsAlgebraic ℚ a
  value : ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (s : K →ₐ[ℚ] ℂ) (x : K), s x = a →
      IsLeast {n | Exceptional s x n} h ∧ conjugateRank s (x^h) = r

/-- Only the general inputs of the threshold theorem are needed below the boundary. -/
def Success (a : ℝ) (k : ℕ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (f : Frame (consecutive a k) L),
    f.Good ∧ (FixedST L → Purity f.s → PoleBound f → EtaleSplits f.s →
      Uniform (consecutive a k) ∧ ∀ u, BoundedRounding (consecutive a k) u → AllUH u)

/-- The negative assertions are unconditional, including for bounded roundings. -/
def Failure (a : ℝ) (k : ℕ) : Prop :=
  ∀ u, BoundedRounding (consecutive a k) u →
    ¬UH ℚ u ∧ ¬Uniform (consecutive a k) ∧
    ∃ T, GeometricThin ℚ T ∧ {m | coords ℚ (u m) ∈ T}.Infinite

variable {a : ℝ} {h k r : ℕ}

/-- The geometric test itself has no Diophantine hypotheses. -/
theorem geometric_test {K : Type} [Field K] [NumberField K] (f : Frame (consecutive a k) K)
    (ha : 1 < a) (hk : 0 < k) {x : K} (he : f.incl x = a)
    (hd : 0 < Rank.collapse f.incl x → 2 * Rank.collapse f.incl x ∣ f.M) :
    BelowThreshold f.incl x k ↔ f.Good := by
  let := f.galois
  apply f.threshold_rank ha hk he
  intro hi hp
  have hv := (dvd_mul_left _ 2).trans (hd hp)
  refine ⟨hv,SmallPower.small_fibres f ha hk he hi rfl hv ?_⟩
  have hx : 1 < ‖f.incl x‖ := by
    rw [he,Complex.norm_real,Real.norm_of_nonneg (by linarith)]
    exact ha
  have hn : x ≠ 0 := by
    intro e
    norm_num [e] at hx
  apply LatticeCases.standard FreeClosure.tests _ _ (hi.pow _)
    (least_exceptional _ hn hi hp).1.2.2
  rw [map_pow,norm_pow]
  exact one_lt_pow₀ hx hp.ne'

theorem success (ha : 1 < a) (halg : IsAlgebraic ℚ a) (hk : 0 < k)
    (hb : ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
      (s : K →ₐ[ℚ] ℂ) (x : K), s x = a → BelowThreshold s x k) : Success a k := by
  obtain ⟨L,_,_,f,x,he,hd,ht⟩ := Covers.threshold ha halg hk
  let := f.galois
  have hg := (geometric_test f ha hk he hd).mp (hb f.incl x he)
  refine ⟨L,inferInstance,inferInstance,f,hg,fun st hp hb' hs => ?_⟩
  have h := ht st hp hb' hs
  obtain ⟨h₁,h₂,-⟩ := h _ (boundedRounding_floor _)
  have hu := h₂.mp (h₁.mp (hb f.incl x he))
  exact ⟨hu,fun u hz => (h u hz).2.2 hu⟩

theorem Threshold.success (hT : Threshold a h r) (hk : 0 < k) (hr : k < r) : Success a k := by
  apply Edge.success hT.large hT.algebraic hk
  intro K _ _ _ s x he n hn
  obtain ⟨hl,hv⟩ := hT.value s x he
  rwa [hn.unique hl,hv]

theorem Threshold.failure (hT : Threshold a h r) (hk : 0 < k) (hr : r ≤ k) : Failure a k := by
  obtain ⟨L,_,_,f,x,he,-⟩ := Frame.exists_consecutive hT.large hT.algebraic k
  let := f.galois
  obtain ⟨hl,hv⟩ := hT.value f.incl x he
  intro u hu
  obtain ⟨hh,hh',T,ht,hi⟩ := Frame.above_failure f.incl he hT.large hk hl (hv.trans_le hr) hu
  exact ⟨mt uh_iff.mp hh,hh',_,extension ht,hi.mono fun _ h => Set.mem_image_of_mem _ h⟩

theorem Threshold.two (hT : Threshold a h 2) : Success a 1 ∧ Failure a 2 :=
  ⟨hT.success (by decide) (by decide),hT.failure (by decide) le_rfl⟩

end RPH.Edge
