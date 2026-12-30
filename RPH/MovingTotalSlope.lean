module

public import RPH.MovingTotalBasic

@[expose] public section


/-! At a fixed auxiliary degree the extra rows have a uniform leading cost.
Use the actual observation times on any subsequence of bad observations. -/
noncomputable section
open Filter Module NumberField Height
open scoped Topology
namespace RPH.Moving.Total

variable {K ι J : Type} [Field K] [NumberField K] [Fintype ι] [Fintype J]
    {S : Finset (FinitePlace K)} {m : ℕ → ℕ}

/-- Left side of the fixed-form inequality, divided by time and normalized
by the absolute degree. In particular the outside term has a plus sign. -/
def fixedCost (S : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → J → Dual K (J → K)) (X : ℕ → J → K)
    (m : ℕ → ℕ) (n : ℕ) : ℝ :=
  (formsSum S L (X n) + (Fintype.card J:ℝ) * outside S (X n)) /
    (m n:ℝ) / (Module.finrank ℚ K:ℝ)

/-- The fixed-form theorem rules out any fixed negative slope. The height
bound B here can depend on the chosen auxiliary degree. -/
theorem fixedCost_lower [Nontrivial J] (st : FixedST K)
    {L : AbsoluteValue K ℝ → J → Dual K (J → K)} {X : ℕ → J → K}
    (hind : ∀ v : Place S, LinearIndependent K (L (absolute v)))
    (hX : Nondegenerate X) (hm : Tendsto m atTop atTop)
    (hh : ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, logHeight (X n) / (m n:ℝ) ≤ B)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, -η < fixedCost S L X m n := by
  obtain ⟨B,hB,hb⟩ := hh
  let d := (Module.finrank ℚ K:ℝ)
  have hd : 0 < d := by unfold d; exact_mod_cast Module.finrank_pos
  let δ := η*d/B
  have hδ : 0 < δ := by unfold δ; positivity
  have h := fixed_bound st (S := S) (L := L) (fun v => hind (.inl v))
    (fun v hv => hind (.inr ⟨v,hv⟩)) hX hδ
  filter_upwards [hm.eventually (eventually_gt_atTop 0),h,hb] with n hn h₁ h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂ hδ.le
  rw [show δ*B = η*d from div_mul_cancel₀ _ hB.ne'] at h₃
  have h₄ := div_lt_div_of_pos_right h₁ (by exact_mod_cast hn : (0:ℝ) < m n)
  rw [mul_div_assoc,neg_mul] at h₄
  apply (lt_div_iff₀ hd).mpr
  rw [neg_mul]
  exact (neg_le_neg h₃).trans_lt h₄

/-- Along indices where the original sum is at most -ε, the normalized
fixed-form cost has upper limit at most -ε s plus the cost of r added rows.
The lower bound comes from a fixed positive threshold in the Subspace Theorem. -/
theorem fixedCost_limsup [Nontrivial ι] {s r : ℕ} [NeZero s] {C ε : ℝ}
    (st : FixedST K) (hm : Tendsto m atTop atTop)
    {L : AbsoluteValue K ℝ → Augmented ι s r → Dual K (Augmented ι s r → K)}
    {X : ℕ → Augmented ι s r → K} {G : Place S → ι → ℕ → ℝ}
    (hind : ∀ v : Place S, LinearIndependent K (L (absolute v)))
    (hX : Nondegenerate X)
    (ho : Sublinear m (fun n => outsidePlus S (X n)))
    (hh : ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, logHeight (X n) / (m n:ℝ) ≤ B)
    (hmain : ∀ v i j, Tendsto (fun n => rowLog L X m v (.inl (i,j)) n - G v i n) atTop (𝓝 0))
    (hmore : ∀ (v : Place S) j, ∀ᶠ n : ℕ in atTop, rowLog L X m v (.inr j) n ≤ C)
    {t : ℕ → ℕ} (ht : StrictMono t) (hbad : ∀ j, (∑ v, ∑ i, G v i (t j)) ≤ -ε) :
    0 ≤ limsup (fixedCost S L X m ∘ t) atTop ∧
    limsup (fixedCost S L X m ∘ t) atTop ≤ -ε*s + (Fintype.card (Place S):ℝ)*r*C := by
  let d := (Module.finrank ℚ K:ℝ)
  have hd : 0 < d := by unfold d; exact_mod_cast Module.finrank_pos
  let R := (Fintype.card (Augmented ι s r):ℝ)
  have hR : 0 ≤ R := by unfold R; positivity
  have h₀ : Tendsto (fun n => R * (outsidePlus S (X n) / (m n:ℝ)) / d) atTop (𝓝 0) := by
    simpa using ((show Tendsto _ _ _ from ho).const_mul R).div_const d
  let A := -ε*s + (Fintype.card (Place S):ℝ)*r*C
  have upper (η : ℝ) (hη : 0 < η) :
      ∀ᶠ j : ℕ in atTop, (fixedCost S L X m ∘ t) j ≤ A + η := by
    filter_upwards [ht.tendsto_atTop.eventually (sum_comparison hmain hmore (half_pos hη)),
      ht.tendsto_atTop.eventually (coordinates hX),
      ht.tendsto_atTop.eventually (h₀.eventually_lt_const (half_pos hη))] with j h₁ hx h₂
    rw [rowLog_sum] at h₁
    have h₃ : R * (outside S (X (t j)) / (m (t j):ℝ)) / d < η/2 :=
      lt_of_le_of_lt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (outside_le S hx) (Nat.cast_nonneg _)) hR) hd.le) h₂
    have h₄ := mul_le_mul_of_nonneg_left (hbad j) (Nat.cast_nonneg s : (0:ℝ) ≤ s)
    simp only [Function.comp_apply, fixedCost, add_div, mul_div_assoc]
    unfold R d at h₃
    rw [mul_div_assoc] at h₃
    unfold A
    linarith
  have lower (η : ℝ) (hη : 0 < η) :
      ∀ᶠ j : ℕ in atTop, -η < (fixedCost S L X m ∘ t) j :=
    ht.tendsto_atTop.eventually (fixedCost_lower st hind hX hm hh hη)
  constructor
  · apply le_limsup_of_le (isBoundedUnder_of_eventually_le (upper 1 zero_lt_one))
    intro b hb
    by_contra! h
    obtain ⟨j,h₁,h₂⟩ := (hb.and (lower (-b) (neg_pos.mpr h))).exists
    linarith
  · apply le_of_forall_pos_le_add
    intro η hη
    exact limsup_le_of_le (isBoundedUnder_of_eventually_ge
      ((lower 1 zero_lt_one).mono fun _ hj => hj.le)).isCoboundedUnder_le (upper η hη)

/-- The constant T is fixed before the degree is selected. -/
theorem negative_slope {s : ℕ → ℕ} (hs : ∀ u, 0 < s u)
    (hr : ∃ r : ℕ → ℕ, StrictMono r ∧
      Tendsto (fun j => (s (r j+1):ℝ) / s (r j)) atTop (𝓝 1))
    {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) :
    ∃ u, -ε * s u + T * ((s (u+1):ℝ) - s u) < 0 := by
  obtain ⟨r,_,hr⟩ := hr
  obtain ⟨j,hj⟩ := (hr.eventually_lt_const
    (show 1 < 1 + ε / T from lt_add_of_pos_right _ (div_pos hε hT))).exists
  have h := (div_lt_iff₀ (by exact_mod_cast hs (r j) : (0:ℝ) < s (r j))).mp hj
  have hx := mul_lt_mul_of_pos_right h hT
  rw [mul_right_comm _ _ T,add_mul,div_mul_cancel₀ _ hT.ne'] at hx
  exact ⟨r j,by linarith⟩

theorem lower_of_ratio [Nontrivial ι] (st : FixedST K) (hm : Tendsto m atTop atTop)
    {G : Place S → ι → ℕ → ℝ} {s : ℕ → ℕ} (hs : ∀ u, 0 < s u) (hmono : Monotone s)
    (hr : ∃ r : ℕ → ℕ, StrictMono r ∧
      Tendsto (fun j => (s (r j+1):ℝ) / s (r j)) atTop (𝓝 1))
    {C : ℝ} (hC : 0 < C)
    (h : ∀ u, Expansion S m G (s u) (Fintype.card ι * (s (u+1) - s u)) C)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, -ε ≤ ∑ v, ∑ i, G v i n := by
  let T := (Fintype.card (Place S):ℝ) * (Fintype.card ι:ℝ) * C
  obtain ⟨u,hu⟩ := negative_slope hs hr (by unfold T; positivity : 0 < T) hε
  let : NeZero (s u) := ⟨(hs u).ne'⟩
  obtain ⟨L,X,hL,hX,ho,hh,hmain,hmore⟩ := h u
  by_contra hn
  have hf : ∃ᶠ n : ℕ in atTop, (∑ v, ∑ i, G v i n) ≤ -ε :=
    (show ∃ᶠ n : ℕ in atTop, ¬ -ε ≤ ∑ v, ∑ i, G v i n from
      fun he => hn (he.mono fun _ he' => not_not.mp he')).mono fun _ h' => (not_le.mp h').le
  obtain ⟨t,ht,hbad⟩ := extraction_of_frequently_atTop hf
  have hl := fixedCost_limsup st hm hL hX ho hh hmain hmore ht hbad
  have h₀ := hl.1.trans hl.2
  rw [Nat.cast_mul,Nat.cast_sub (hmono (Nat.le_succ u))] at h₀
  unfold T at hu
  linarith

end RPH.Moving.Total
