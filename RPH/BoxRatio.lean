module

public import RPH.BoxWidth

@[expose] public section


/-! A signed correction to every facet. Translating the smaller set of rows
  puts them inside the original box. A fixed-width strip controls the ratio. -/
noncomputable section
open RPH.Laurent Filter
open scoped Classical Topology
namespace RPH.Box
variable {s l L B : ℕ}

def width (c : Face s → ℤ) : ℕ := Finset.univ.sup fun i => (c i).toNat

theorem le_width (c : Face s → ℤ) (i : Face s) : c i ≤ (width c : ℤ) := by
  have h : (c i).toNat ≤ width c := Finset.le_sup (f := fun j => (c j).toNat) (Finset.mem_univ i)
  omega

def corrected (l L B : ℕ) (c : Face s → ℤ) : Finset (Exponent s l) :=
  (region s l L (B + width (-c))).filter fun x => ∀ i, forms L i x ≤ (B : ℤ) - c i

theorem mem_corrected (c : Face s → ℤ) (hs : 0 < s) (hL : 0 < L) (x : Exponent s l) :
    x ∈ corrected l L B c ↔ ∀ i, forms L i x ≤ (B : ℤ) - c i := by
  rw [corrected,Finset.mem_filter,region_eq hL hs]
  refine and_iff_right_of_imp fun h i => ?_
  have hh := le_width (-c) i
  rw [Pi.neg_apply] at hh
  have := h i
  omega

theorem fits (c : Face s → ℤ) (hs : 0 < s) (hL : 0 < L)
    {μ : Exponent s l} (hμ : ∀ i, forms L i μ ≤ c i) (B : ℕ) :
    (corrected l L B c).image (· + μ) ⊆ region s l L B := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  apply (region_eq hL hs _).mpr
  intro i
  rw [map_add]
  exact (add_le_add le_rfl (hμ i)).trans
    (le_sub_iff_add_le.mp ((mem_corrected c hs hL _).mp hy i))

theorem fit_card (c : Face s → ℤ) (hs : 0 < s) (hL : 0 < L)
    {μ : Exponent s l} (hμ : ∀ i, forms L i μ ≤ c i) (B : ℕ) :
    (corrected l L B c).card ≤ (region s l L B).card := by
  simpa [Finset.card_image_of_injective _ (add_left_injective μ)] using
    Finset.card_le_card (fits c hs hL hμ B)

theorem inner (c : Face s → ℤ) (hs : 0 < s) (hL : 0 < L)
    (hB : width c ≤ B) : region s l L (B-width c) ⊆ corrected l L B c := by
  intro x hx
  apply (mem_corrected c hs hL _).mpr
  intro i
  have hh := (region_eq hL hs _).mp hx i
  have := le_width c i
  omega

theorem correction_bound (c : Face s → ℤ) (hs : 0 < s) (hL : 0 < L)
    (hB : width c ≤ B) (l : ℕ) :
    (region s l L B).card ≤ (corrected l L B c).card +
      s*(2*width c)*(2*B+1)^(s+l-1) :=
  (strip hs hL l B (width c)).trans (Nat.add_le_add_right
    (Finset.card_le_card (inner c hs hL hB)) _)

theorem factor_bound {p d t q C : ℕ} (hp : 0 < p) (hB : 0 < B)
    (ht : d ≤ t + q * (2*B+1)^(p-1)) (hd : B^p ≤ C*d) :
    (d-t)*B ≤ q*3^(p-1)*C*d := by
  calc
    (d-t)*B ≤ (q*(2*B+1)^(p-1))*B :=
      Nat.mul_le_mul_right B (Nat.sub_le_iff_le_add'.mpr ht)
    _ ≤ (q*(3*B)^(p-1))*B := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    _ = q*3^(p-1)*B^p := by
      rw [mul_pow, ← mul_assoc q,mul_assoc (q * _),← pow_succ,Nat.sub_add_cancel hp]
    _ ≤ _ := by rw [mul_assoc (q * _) C d]; exact Nat.mul_le_mul_left _ hd

theorem limit_one {d t : ℕ → ℕ} (C : ℕ)
    (h : ∀ᶠ B in atTop, 0 < d B ∧ t B ≤ d B ∧ (d B - t B)*B ≤ C*d B) :
    Tendsto (fun B => (t B : ℝ) / (d B : ℝ)) atTop (𝓝 1) := by
  have hc : Tendsto (fun B : ℕ => (C : ℝ) / (B : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl := (tendsto_const_nhds (x := (1 : ℝ))).sub hc
  rw [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [h,eventually_gt_atTop 0] with B hB hb
    have hd : (0 : ℝ) < d B := by exact_mod_cast hB.1
    have hb' : (0 : ℝ) < B := by exact_mod_cast hb
    have he : ((d B : ℝ) - t B)*B ≤ (C : ℝ)*d B := by
      rw [← Nat.cast_sub hB.2.1]; exact_mod_cast hB.2.2
    change 1 - (C : ℝ)/B ≤ (t B : ℝ) / d B
    rw [sub_le_comm,one_sub_div hd.ne',div_le_div_iff₀ hd hb']
    exact he
  · filter_upwards [h] with B hB
    exact div_le_one_of_le₀ (by exact_mod_cast hB.2.1) (Nat.cast_nonneg _)

theorem ratio (c : Face s → ℤ) (hs : 0 < s) (hL : 0 < L)
    {μ : Exponent s l} (hμ : ∀ i, forms L i μ ≤ c i) :
    Tendsto (fun B => ((corrected l L B c).card : ℝ) / (region s l L B).card) atTop (𝓝 1) := by
  apply limit_one (s*(2*width c)*3^(s+l-1)*(L*l+1)^(s+l))
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (width c)] with B hB hb
  have hd := count_lower s l L B
  refine ⟨?_,fit_card c hs hL hμ B,
    factor_bound (by omega) hB (correction_bound c hs hL hb l) hd⟩
  by_contra! he
  rw [Nat.eq_zero_of_le_zero he,mul_zero] at hd
  exact (pow_pos hB (s+l)).not_ge hd

end RPH.Box
