module

public import RPH.SimplePrimeRadLoss
public import RPH.Limits

@[expose] public section


/-! One upper bound on the untruncated sum implies all three
asymptotic equalities and the estimate for repeated prime powers. -/
noncomputable section
open Filter Finset
open scoped Topology
namespace RPH.SimplePrime
variable {m : ℕ → ℕ}

theorem repeated_small (hm : StrictMono m) (T : Finset ℕ) (b : ℕ → ℤ)
    (hu : ∃ u, Sublinear m u ∧ ∀ᶠ n in atTop,
      untruncated T (b n) ≤ lograd (b n) + u n) :
    Sublinear m (fun n => repeated T (b n)) := by
  obtain ⟨u,h,h'⟩ := hu
  have hv := (h.add (sublinear_const hm (∑ p ∈ T, Real.log p))).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
    (Eventually.of_forall fun n => div_nonneg (repeated_nonneg T (b n)) (Nat.cast_nonneg _)) ?_
  filter_upwards [h'] with n hn
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (repeated_bound T (b n)).trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (sub_le_iff_le_add'.mpr hn) _) (by norm_num))

theorem log_divisor_asymptotic (hm : StrictMono m) (T : Finset ℕ) (b : ℕ → ℤ)
    (h : Sublinear m (fun n => repeated T (b n)))
    (L : ℤ → ℝ) (hl : ∀ a, logR1 a ≤ L a) (hr : ∀ a, L a ≤ lograd a) :
    Sublinear m (fun n => L (b n) - untruncated T (b n)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h.const_mul (-1))
    (sublinear_const hm (∑ p ∈ T, Real.log p)) ?_ ?_
  · refine Eventually.of_forall fun n => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    linarith [simple_remainder T (b n),hl (b n)]
  · refine Eventually.of_forall fun n => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    linarith [lograd_bound T (b n),hr (b n)]

theorem three_logs (hm : StrictMono m) (T : Finset ℕ) (b : ℕ → ℤ)
    (hu : ∃ u, Sublinear m u ∧ ∀ᶠ n in atTop,
      untruncated T (b n) ≤ lograd (b n) + u n) :
    Sublinear m (fun n => logR1 (b n) - untruncated T (b n)) ∧
    Sublinear m (fun n => logsf (b n) - untruncated T (b n)) ∧
    Sublinear m (fun n => lograd (b n) - untruncated T (b n)) := by
  have h := log_divisor_asymptotic hm T b (repeated_small hm T b hu)
  have ht (a) := (logR1_le_logsf a).trans (logsf_le_lograd a)
  exact ⟨h _ (fun _ => le_rfl) ht,h _ logR1_le_logsf logsf_le_lograd,h _ ht (fun _ => le_rfl)⟩

end RPH.SimplePrime
