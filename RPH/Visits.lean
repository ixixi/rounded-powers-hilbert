module

public import RPH.CoverLattice
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section


/-! Optimal asymptotic frequency of visits to a fixed thin set. -/
noncomputable section
open scoped Classical Topology
open Filter Finset
namespace RPH.Visits
variable {k M : ℕ} {z : ℕ → Fin k → ℤ}

/-- Positive times up to and including the cutoff. -/
def times (z : ℕ → Fin k → ℤ) (T : Set (Fin k → ℚ)) (H : ℕ) : Finset ℕ :=
  (range (H+1)).filter (fun m => m ≠ 0 ∧ Covers.coords ℚ (z m) ∈ T)

def density (z : ℕ → Fin k → ℤ) (T : Set (Fin k → ℚ)) (H : ℕ) : ℝ :=
  ((times z T H).card : ℝ) / H

def bad (M : ℕ) (good : ℕ → Prop) : Finset ℕ := (range M).filter fun c => ¬ good c

def rate (M : ℕ) (good : ℕ → Prop) : ℝ := ((bad M good).card : ℝ) / M

def periodic (M : ℕ) (good : ℕ → Prop) (n : ℕ) : Finset ℕ :=
  (range n).filter (fun m => ¬ good (m % M))

theorem count_blocks (M : ℕ) (good : ℕ → Prop) (q r : ℕ) :
    (periodic M good (M*q+r)).card = q * (bad M good).card + (periodic M good r).card := by
  let w (m : ℕ) : ℕ := if ¬ good (m % M) then 1 else 0
  have hw (n) : (periodic M good n).card = ∑ i ∈ range n, w i := by
    exact card_filter _ _
  have hm : (periodic M good M) = bad M good := by
    ext i
    simp only [periodic,bad,mem_filter,mem_range]
    exact and_congr_right fun hi => by rw [Nat.mod_eq_of_lt hi]
  have step (q r) : (periodic M good (M*q+r)).card =
      (periodic M good (M*q)).card + (periodic M good r).card := by
    rw [hw,hw,hw,sum_range_add]
    simp [w]
  have he (q : ℕ) : (periodic M good (M*q)).card = q * (bad M good).card := by
    induction q with
    | zero => simp [periodic]
    | succ q ih => rw [Nat.mul_succ,step,hm,ih,Nat.succ_mul]
  rw [step,he]

theorem periodic_bound (hM : 0 < M) (good : ℕ → Prop) (n : ℕ) :
    |((periodic M good n).card : ℝ) - rate M good * n| ≤ M := by
  let q := n/M
  let r := n%M
  have er : n = M*q+r := (Nat.div_add_mod n M).symm
  have hr : (r:ℝ) ≤ M := by exact_mod_cast (Nat.mod_lt n hM).le
  have hp : ((periodic M good r).card : ℝ) ≤ r := by
    exact_mod_cast (card_filter_le (range r) _).trans (le_of_eq (card_range _))
  have hb : ((bad M good).card : ℝ) ≤ M := by
    exact_mod_cast (card_filter_le (range M) _).trans (le_of_eq (card_range _))
  have he : ((bad M good).card : ℝ) = rate M good * M :=
    (div_mul_cancel₀ _ (by positivity : (M:ℝ) ≠ 0)).symm
  have hu : rate M good * r ≤ M := by
    apply le_trans _ hb
    exact (mul_le_mul_of_nonneg_left hr (show 0 ≤ rate M good from div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans_eq he.symm
  have hl : 0 ≤ rate M good * r := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  rw [er, count_blocks]
  push_cast
  rw [he]
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

def Maximum (z : ℕ → Fin k → ℤ) (d : ℝ) : Prop :=
  (∀ T, Covers.GeometricThin ℚ T →
    (∃ C : ℝ, ∀ H, ((times z T H).card : ℝ) ≤ d * H + C) ∧
      limsup (density z T) atTop ≤ d) ∧
  ∃ T, Covers.GeometricThin ℚ T ∧
    (∃ C : ℝ, ∀ H, |((times z T H).card : ℝ) - d * H| ≤ C) ∧
    Tendsto (density z T) atTop (𝓝 d) ∧ limsup (density z T) atTop = d

theorem limit_upper {T : Set (Fin k → ℚ)} {d C : ℝ}
    (h : ∀ H, ((times z T H).card : ℝ) ≤ d * H + C) :
    limsup (density z T) atTop ≤ d := by
  have he : Tendsto (fun H : ℕ => d + C / H) atTop (𝓝 d) := by
    simpa using (tendsto_const_nhds (x := d)).add
      ((tendsto_const_nhds (x := C)).div_atTop tendsto_natCast_atTop_atTop)
  apply le_trans _ he.limsup_eq.le
  apply limsup_le_limsup _ (isCoboundedUnder_le_of_le _ (x := (0:ℝ))
    (fun _ => by unfold density; positivity)) he.isBoundedUnder_le
  filter_upwards [eventually_gt_atTop (0:ℕ)] with H hH
  rw [density,div_le_iff₀ (by positivity : (0:ℝ) < H),add_mul,div_mul_cancel₀ _ (by positivity)]
  exact h H

theorem limit_of_bound {T : Set (Fin k → ℚ)} {d C : ℝ}
    (h : ∀ H, |((times z T H).card : ℝ) - d * H| ≤ C) :
    Tendsto (density z T) atTop (𝓝 d) := by
  have he : Tendsto (fun H : ℕ => C / H) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := C)).div_atTop tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun H : ℕ => d - C / H) atTop (𝓝 d) by
      simpa using (tendsto_const_nhds (x := d)).sub he)
    (show Tendsto (fun H : ℕ => d + C / H) atTop (𝓝 d) by
      simpa using (tendsto_const_nhds (x := d)).add he)
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with H hH
    rw [density,le_div_iff₀ (by positivity : (0:ℝ) < H),sub_mul,div_mul_cancel₀ _ (by positivity)]
    linarith [(abs_le.mp (h H)).1]
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with H hH
    rw [density,div_le_iff₀ (by positivity : (0:ℝ) < H),add_mul,div_mul_cancel₀ _ (by positivity)]
    linarith [(abs_le.mp (h H)).2]

theorem thin_periodic (M : ℕ) (good : ℕ → Prop)
    (hb : ∀ c < M, ¬ good c → ∃ T, Covers.GeometricThin ℚ T ∧
      ∀ m, m % M = c → Covers.coords ℚ (z m) ∈ T) (hM : 0 < M) :
    ∃ T, Covers.GeometricThin ℚ T ∧ ∀ m, ¬ good (m % M) → Covers.coords ℚ (z m) ∈ T := by
  have h (s : Finset ℕ) (hs : s ⊆ bad M good) :
      ∃ T, Covers.GeometricThin ℚ T ∧ ∀ m, m % M ∈ s → Covers.coords ℚ (z m) ∈ T := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨_,Covers.extension (PolyThin.closed 1 one_ne_zero),by simp⟩
    | @insert i s _ ih =>
      have hi := mem_filter.mp (hs (mem_insert_self i s))
      obtain ⟨T,ht,he⟩ := hb i (mem_range.mp hi.1) hi.2
      obtain ⟨S,hs',he'⟩ := ih (fun _ h => hs (mem_insert_of_mem h))
      refine ⟨_,ht.union hs',fun m hm => ?_⟩
      exact (mem_insert.mp hm).imp (he m) (he' m)
  obtain ⟨T,ht,he⟩ := h _ (Finset.Subset.refl _)
  exact ⟨_,ht,fun m hm => he m (mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt m hM),hm⟩)⟩

theorem maximum (hM : 0 < M) (good : ℕ → Prop)
    (ha : ∀ T, Covers.GeometricThin ℚ T →
      {m | good (m % M) ∧ Covers.coords ℚ (z m) ∈ T}.Finite)
    (hb : ∀ c < M, ¬ good c → ∃ T, Covers.GeometricThin ℚ T ∧
      ∀ m, m % M = c → Covers.coords ℚ (z m) ∈ T) :
    Maximum z (rate M good) := by
  have upper (T) (ht : Covers.GeometricThin ℚ T) :
      ∃ C : ℝ, ∀ H, ((times z T H).card : ℝ) ≤ rate M good * H + C := by
    let s := (ha T ht).toFinset
    refine ⟨M + rate M good + s.card,fun H => ?_⟩
    have he : times z T H ⊆ periodic M good (H+1) ∪ s := by
      intro m hm
      obtain ⟨hi,_,hj⟩ := mem_filter.mp hm
      by_cases hg : good (m % M)
      · exact mem_union_right _ ((ha T ht).mem_toFinset.mpr ⟨hg,hj⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hi,hg⟩)
    have he' : ((times z T H).card : ℝ) ≤ (periodic M good (H+1)).card + (s.card:ℝ) := by
      exact_mod_cast (card_le_card he).trans (card_union_le _ _)
    have hc := (abs_le.mp (periodic_bound hM good (H+1))).2
    push_cast at hc
    linarith
  constructor
  · intro T ht
    obtain ⟨C,hC⟩ := upper T ht
    exact ⟨⟨C,hC⟩,limit_upper hC⟩
  obtain ⟨T,ht,he⟩ := thin_periodic M good hb hM
  obtain ⟨C,hC⟩ := upper T ht
  have Hbound (H : ℕ) :
      |((times z T H).card : ℝ) - rate M good * H| ≤ max C (M+1 : ℝ) := by
    apply abs_le.mpr
    constructor
    · have hsub : periodic M good H ⊆ insert 0 (times z T H) := by
        intro m hm
        obtain ⟨hi,hj⟩ := mem_filter.mp hm
        apply mem_insert.mpr
        exact or_iff_not_imp_left.mpr fun hm' => mem_filter.mpr
          ⟨mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hi)),hm',he m hj⟩
      have hle : ((periodic M good H).card : ℝ) ≤ (times z T H).card + (1:ℝ) := by
        exact_mod_cast (card_le_card hsub).trans (card_insert_le _ _)
      linarith [(abs_le.mp (periodic_bound hM good H)).1, le_max_right C (M+1:ℝ)]
    · linarith [hC H,le_max_left C (M+1:ℝ)]
  exact ⟨T,ht,⟨_,Hbound⟩,limit_of_bound Hbound,(limit_of_bound Hbound).limsup_eq⟩


theorem rate_of_dvd {h : ℕ} (hM : 0 < M) (hd : h ∣ M) (good G : ℕ → Prop)
    (he : ∀ c < M, good c ↔ G (c % h)) : rate M good = rate h G := by
  have e : bad M good = periodic h G M := by
    ext i
    simp only [bad,periodic,mem_filter,mem_range]
    exact and_congr_right fun hi => not_congr (he i hi)
  unfold rate
  rw [e]
  obtain ⟨q,rfl⟩ := hd
  have hq : 0 < q := Nat.pos_of_mul_pos_left hM
  have hh : 0 < h := Nat.pos_of_mul_pos_right hM
  have hn : (periodic h G (h*q)).card = q * (bad h G).card := by
    simpa [periodic] using count_blocks h G q 0
  rw [hn]
  push_cast
  field_simp

theorem zero (h : Covers.UH ℚ z) : Maximum z 0 := by
  have he : rate 1 (fun _ => True) = 0 := by simp [rate,bad]
  rw [← he]
  exact maximum Nat.one_pos _ (by simpa [Covers.UH] using h) (by simp)

theorem one {T : Set (Fin k → ℚ)} (ht : Covers.GeometricThin ℚ T)
    (he : ∀ m, Covers.coords ℚ (z m) ∈ T) : Maximum z 1 := by
  have hr : rate 1 (fun _ => False) = 1 := by simp [rate,bad]
  rw [← hr]
  exact maximum Nat.one_pos _ (by simp) (fun _ _ _ => ⟨T,ht,fun m _ => he m⟩)

end RPH.Visits
