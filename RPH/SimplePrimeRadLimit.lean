module

public import RPH.SimplePrimeRadPlaces
public import RPH.SimplePrimeRadSqueeze
public import RPH.Moving

@[expose] public section


/-! From the number-field estimate to the rational-prime formula.
Only the places added to the original excluded set need small local
logarithms. All errors are measured at the original observation times. -/
noncomputable section
open scoped Classical Topology
open NumberField Filter Finset RPH.Moving RPH.ModelHeight
namespace RPH.SimplePrime

variable {K : Type} [Field K] [NumberField K] {m : ℕ → ℕ}

theorem recover_sum (b : ℕ → ℤ) (hb : ∀ᶠ n in atTop, b n ≠ 0)
    (T : Finset ℕ) (S : Finset (FinitePlace K)) (hs : above K T ⊆ S)
    (hl : ∀ v : ↥S, v.val ∉ above K T →
      Sublinear m (fun n => localLog (S := S) (.inr v) (b n : K)))
    (hu : ∃ u, Sublinear m u ∧ ∀ᶠ n in atTop,
      away S (fun v => -Real.log (v (b n : K))) / (Module.finrank ℚ K : ℝ) ≤
        lograd (b n) + u n) :
    ∃ u, Sublinear m u ∧ ∀ᶠ n in atTop,
      untruncated T (b n) ≤ lograd (b n) + u n := by
  obtain ⟨u,h,h'⟩ := hu
  let g := fun (v : FinitePlace K) (n : ℕ) => -Real.log (v (b n : K))
  have hv (v) (hv : v ∈ S \ above K T) : Sublinear m (g v) := by
    obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
    have ha := (hl ⟨v,hv⟩ hv').const_mul (-(Module.finrank ℚ K : ℝ))
    have hn : (Module.finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
    simpa only [localLog,weight,absolute,Sum.elim_inr,one_mul,neg_mul,mul_div_cancel₀ _ hn]
      using! ha
  have hg : Sublinear m (fun n => ∑ v ∈ S \ above K T, g v n) := by
    unfold Sublinear at *
    simpa only [sum_div,sum_const_zero] using tendsto_finsetSum _ hv
  refine ⟨_,h.add (hg.const_mul (Module.finrank ℚ K : ℝ)⁻¹),?_⟩
  filter_upwards [hb,h'] with n hn hn'
  rw [← away_untruncated K T (b n) hn,← add_assoc]
  refine le_trans ?_ (add_le_add_left hn' _)
  change ((∑ᶠ v, g v n) - ∑ v ∈ above K T, g v n) / _ ≤
    ((∑ᶠ v, g v n) - ∑ v ∈ S, g v n) / _ + _ * (∑ v ∈ S \ above K T, g v n)
  rw [← sum_sdiff hs,inv_mul_eq_div]
  exact le_of_eq (by ring)

theorem convert_away (hm : StrictMono m) (b : ℕ → ℤ) (hb : ∀ᶠ n in atTop, b n ≠ 0)
    (T : Finset ℕ) (S : Finset (FinitePlace K)) (hs : above K T ⊆ S)
    (hl : ∀ v : ↥S, v.val ∉ above K T →
      Sublinear m (fun n => localLog (S := S) (.inr v) (b n : K)))
    (hu : ∃ u, Sublinear m u ∧ ∀ᶠ n in atTop,
      away S (fun v => -Real.log (v (b n : K))) / (Module.finrank ℚ K : ℝ) ≤
        lograd (b n) + u n) :
    Sublinear m (fun n => logR1 (b n) - untruncated T (b n)) ∧
    Sublinear m (fun n => logsf (b n) - untruncated T (b n)) ∧
    Sublinear m (fun n => lograd (b n) - untruncated T (b n)) :=
  three_logs hm T b (recover_sum b hb T S hs hl hu)

theorem convert_all (hm : StrictMono m) (b : ℕ → ℤ) (hb : ∀ᶠ n in atTop, b n ≠ 0)
    (S : Finset (FinitePlace K))
    (hl : ∀ v : ↥S, Sublinear m (fun n => localLog (S := S) (.inr v) (b n : K)))
    (hu : ∃ u, Sublinear m u ∧ ∀ᶠ n in atTop,
      away S (fun v => -Real.log (v (b n : K))) / (Module.finrank ℚ K : ℝ) ≤
        lograd (b n) + u n) :
    Sublinear m (fun n => logR1 (b n) - Real.log |(b n : ℝ)|) ∧
    Sublinear m (fun n => logsf (b n) - Real.log |(b n : ℝ)|) ∧
    Sublinear m (fun n => lograd (b n) - Real.log |(b n : ℝ)|) := by
  obtain ⟨h₁,h₂,h₃⟩ := convert_away hm b hb ∅ S (by simp [above]) (fun v _ => hl v) hu
  refine ⟨h₁.congr' ?_,h₂.congr' ?_,h₃.congr' ?_⟩ <;>
    filter_upwards [hb] with n hn <;> rw [untruncated_empty _ hn]

end RPH.SimplePrime
