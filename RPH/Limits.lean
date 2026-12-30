module

public import RPH.Box

@[expose] public section


/-! Limit arguments after dividing by the true observation times. The geometric
inequalities that enter these arguments are explicit hypotheses. -/
noncomputable section
open Filter
open scoped Topology
namespace RPH

theorem Sublinear.const_mul {m : ℕ → ℕ} {f : ℕ → ℝ} (h : Sublinear m f) (C : ℝ) :
    Sublinear m (fun j => C * f j) := by
  unfold Sublinear at *
  simpa only [mul_div_assoc, mul_zero] using h.const_mul C

theorem sublinear_const {m : ℕ → ℕ} (hm : StrictMono m) (C : ℝ) :
    Sublinear m (fun _ => C) :=
  (tendsto_const_nhds (x := C)).div_atTop
    (tendsto_natCast_atTop_atTop.comp hm.tendsto_atTop)

/-- Consequence (10) after the local lower bounds and the global inequality (9).
The threshold in the Vojta input may depend on ε. -/
theorem outside_sublinear {m : ℕ → ℕ} (hm : StrictMono m)
    (outside inside canonical base ample : ℕ → ℝ)
    (hnn : ∀ᶠ j in atTop, 0 ≤ outside j)
    (hsum : ∀ᶠ j in atTop, outside j + inside j ≤ canonical j + base j)
    (hbase : Sublinear m base)
    (hinside : ∃ loss, Sublinear m loss ∧ ∀ᶠ j in atTop, -loss j ≤ inside j)
    (hample : ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, ample j ≤ C * m j)
    (hvojta : ∀ ε : ℝ, 0 < ε → ∃ D : ℝ,
      ∀ᶠ j in atTop, canonical j ≤ ε * ample j + D) :
    Sublinear m outside := by
  obtain ⟨C,hC,hA⟩ := hample
  obtain ⟨loss,hloss,hi⟩ := hinside
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · filter_upwards [hnn] with j hj
    exact hb.trans_le (div_nonneg hj (Nat.cast_nonneg _))
  let ε := (b/2)/C
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨D,hD⟩ := hvojta ε hε
  have he := (hbase.add hloss).add (sublinear_const hm D)
  filter_upwards [hsum,hi,hA,hD,hm.tendsto_atTop.eventually (eventually_ge_atTop 1),
    Tendsto.eventually he (gt_mem_nhds (half_pos hb))] with j hj hji hjA hjD hjm hjt
  have hm' : (0 : ℝ) < m j := by exact_mod_cast hjm
  have hsmall := (div_lt_iff₀ hm').mp hjt
  have hu := mul_le_mul_of_nonneg_left hjA hε.le
  rw [← mul_assoc, show ε * C = b/2 by exact div_mul_cancel₀ _ hC.ne'] at hu
  exact (div_lt_iff₀ hm').mpr (by linarith)

/-- The estimate for the polar function after the boundary terms have vanished. -/
theorem pole_sublinear {m : ℕ → ℕ} {outside base pole : ℕ → ℝ}
    (C : ℝ) (ho : Sublinear m outside) (hb : Sublinear m base)
    (hnn : ∀ᶠ j in atTop, 0 ≤ pole j)
    (hle : ∀ᶠ j in atTop, pole j ≤ C * outside j + base j) : Sublinear m pole := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((ho.const_mul C).add hb) ?_ ?_
  · exact hnn.mono fun j hj => div_nonneg hj (Nat.cast_nonneg _)
  · exact hle.mono fun j hj => div_le_div_of_nonneg_right hj (Nat.cast_nonneg _)

/-- The costs of powers are controlled with S and the pole fixed. -/
theorem power_sublinear {m : ℕ → ℕ} {pole cleared factor : ℕ → ℝ}
    (N : ℕ) (hp : Sublinear m pole) (hf : Sublinear m factor)
    (hnn : ∀ j, 0 ≤ cleared j)
    (hle : ∀ j, cleared j ≤ factor j + N * pole j) : Sublinear m cleared :=
  (hf.add (hp.const_mul N)).mono hnn hle

/-- At each fixed power the normalized dimension of the kernel tends to one.
The cost of the extra basis vector may depend on the power. -/
theorem width_limit (R T a w : ℝ) (ratio : ℕ → ℝ) (hr : Tendsto ratio atTop (𝓝 1))
    (h : ∀ᶠ B in atTop, 0 ≤ R - ratio B * a * w + (1 - ratio B) * T) : a * w ≤ R := by
  have ht := ((tendsto_const_nhds (x := R)).sub ((hr.mul_const a).mul_const w)).add
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hr).mul_const T)
  simpa [sub_nonneg] using ge_of_tendsto ht h

/-- The power is chosen *after* the uniform cost is fixed. -/
theorem ramification_contradiction {w : ℝ} (hw : 0 < w) (R : ℝ)
    {e : ℕ} (he : 0 < e)
    (h : ∀ N : ℕ, 0 < N → ∃ (a : ℕ) (T : ℝ) (ratio : ℕ → ℝ),
      N ≤ a * e ∧ Tendsto ratio atTop (𝓝 1) ∧
      ∀ᶠ B in atTop, 0 ≤ R - ratio B * a * w + (1 - ratio B) * T) : False := by
  obtain ⟨n,hn⟩ := exists_nat_gt (R/w)
  obtain ⟨a,T,r,hle,hr,hcost⟩ := h ((n+1)*e) (Nat.mul_pos (Nat.succ_pos _) he)
  have ha : n+1 ≤ a := Nat.le_of_mul_le_mul_right hle he
  have hb := width_limit R T (a : ℝ) w r hr hcost
  exact (div_lt_iff₀ hw).mp hn |>.not_ge
    (le_trans (mul_le_mul_of_nonneg_right (show (n : ℝ) ≤ a by exact_mod_cast (show n ≤ a by omega)) hw.le) hb)

end RPH
