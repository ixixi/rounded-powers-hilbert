module

public import Mathlib.Algebra.FiniteSupport.Basic
public import RPH.Exchange
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section


/-! Fixed forms use unnormalised local logs. Dividing both sides by the
absolute degree gives the convention used in the manuscript. -/
noncomputable section
open Filter Module NumberField Height
open scoped Topology
namespace RPH.Moving

variable {K J : Type} [Field K] [NumberField K] [Fintype J]

def supNorm (v : AbsoluteValue K ℝ) (x : J → K) : ℝ := ⨆ j, v (x j)

omit [NumberField K] in
theorem norm_pos {x : J → K} (hx : x ≠ 0) (v : AbsoluteValue K ℝ) :
    0 < supNorm v x := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  exact (v.pos hj).trans_le (Finite.le_ciSup (fun i => v (x i)) j)

def quotient (v : AbsoluteValue K ℝ) (L : J → Dual K (J → K)) (x : J → K) :=
  ∏ i, v (L i x) / supNorm v x

def approxProd (S : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → J → Dual K (J → K)) (x : J → K) : ℝ :=
  (∏ v : InfinitePlace K, quotient v.val (L v.val) x ^ v.mult) *
    ∏ v ∈ S, quotient v.val (L v.val) x

/-- The fixed-target input with all infinite places, identity extension
and identity algebra map, as in the external comparison. -/
def FixedST (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (J : Type) [Fintype J] [Nontrivial J] (S : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → J → Dual K (J → K)),
    (∀ v : InfinitePlace K, LinearIndependent K (L v.val)) →
    (∀ v ∈ S, LinearIndependent K (L v.val)) →
    ∀ δ : ℝ, 0 < δ → ∃ T : Finset (Submodule K (J → K)),
      (∀ W ∈ T, W ≠ ⊤) ∧ ∀ x, x ≠ 0 →
        approxProd S L x ≤ mulHeight x ^ (-(Fintype.card J : ℝ) - δ) →
          ∃ W ∈ T, x ∈ W

def localSum (S : Finset (FinitePlace K)) (f : AbsoluteValue K ℝ → ℝ) :=
  (∑ v : InfinitePlace K, (v.mult:ℝ) * f v.val) + ∑ v ∈ S, f v.val

def formsSum (S : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → J → Dual K (J → K)) (x : J → K) :=
  localSum S (fun v => ∑ i, Real.log (v (L v i x)))

def outside (S : Finset (FinitePlace K)) (x : J → K) :=
  (∑ᶠ v : FinitePlace K, Real.log (supNorm v.val x)) -
    ∑ v ∈ S, Real.log (supNorm v.val x)

theorem height_split (S : Finset (FinitePlace K)) {x : J → K} (hx : x ≠ 0) :
    logHeight x = localSum S (fun v => Real.log (supNorm v x)) + outside S x := by
  rw [logHeight_eq_log_mulHeight,NumberField.mulHeight_eq hx]
  have ha (v : InfinitePlace K) : 0 < supNorm v.val x ^ v.mult := pow_pos (norm_pos hx _) _
  have hb : (∏ᶠ v : FinitePlace K, supNorm v.val x) ≠ 0 := by
    intro h
    apply mulHeight_ne_zero x
    rw [NumberField.mulHeight_eq hx]
    change _ * (∏ᶠ v : FinitePlace K, supNorm v.val x) = 0
    rw [h,mul_zero]
  change Real.log ((∏ v : InfinitePlace K, supNorm v.val x ^ v.mult) *
    ∏ᶠ v : FinitePlace K, supNorm v.val x) = _
  rw [Real.log_mul (Finset.prod_pos (fun v _ => ha v)).ne' hb,
    Real.log_prod (fun v _ => (ha v).ne'),Real.log_finprod (fun _ => norm_pos hx _)]
  simp only [Real.log_pow,localSum,outside]
  ring

omit [NumberField K] in
theorem quotient_pos {v : AbsoluteValue K ℝ} {x : J → K} (hx : x ≠ 0)
    {L : J → Dual K (J → K)} (hl : ∀ i, L i x ≠ 0) : 0 < quotient v L x :=
  Finset.prod_pos fun i _ => div_pos (v.pos (hl i)) (norm_pos hx v)

omit [NumberField K] in
theorem log_quotient (v : AbsoluteValue K ℝ) {x : J → K} (hx : x ≠ 0)
    {L : J → Dual K (J → K)} (hl : ∀ i, L i x ≠ 0) :
    Real.log (quotient v L x) =
      (∑ i, Real.log (v (L i x))) - (Fintype.card J:ℝ) * Real.log (supNorm v x) := by
  unfold quotient
  rw [Real.log_prod (fun i _ => (div_pos (v.pos (hl i)) (norm_pos hx v)).ne')]
  simp only [Real.log_div (v.pos (hl _)).ne' (norm_pos hx v).ne', Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem log_approx {S : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → J → Dual K (J → K)} {x : J → K} (hx : x ≠ 0)
    (hi : ∀ (v : InfinitePlace K) i, L v.val i x ≠ 0)
    (hf : ∀ v ∈ S, ∀ i, L v.val i x ≠ 0) :
    0 < approxProd S L x ∧ Real.log (approxProd S L x) =
      formsSum S L x + (Fintype.card J:ℝ)*outside S x - (Fintype.card J:ℝ)*logHeight x := by
  have ha (v : InfinitePlace K) : 0 < quotient v.val (L v.val) x ^ v.mult :=
    pow_pos (quotient_pos hx (hi v)) _
  have hb (v) (hv : v ∈ S) : 0 < quotient v.val (L v.val) x := quotient_pos hx (hf v hv)
  have hA := Finset.prod_pos (s := Finset.univ) (fun v _ => ha v)
  have hB := Finset.prod_pos hb
  refine ⟨mul_pos hA hB,?_⟩
  rw [approxProd,Real.log_mul hA.ne' hB.ne',Real.log_prod (fun v _ => (ha v).ne'),
    Real.log_prod (fun v hv => (hb v hv).ne'),height_split S hx]
  have ei (v : InfinitePlace K) :
      Real.log (quotient v.val (L v.val) x ^ v.mult) =
        (v.mult:ℝ) * (∑ i, Real.log (v.val (L v.val i x))) -
        (Fintype.card J:ℝ) * ((v.mult:ℝ) * Real.log (supNorm v.val x)) := by
    rw [Real.log_pow,log_quotient _ hx (hi v)]
    ring
  rw [Finset.sum_congr rfl (fun v _ => ei v),
    Finset.sum_congr (s₁ := S) rfl (fun v hv => log_quotient _ hx (hf v hv))]
  simp only [formsSum,localSum,Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

/-- Equivalence with the additive inequality, with the positive exterior term. -/
theorem threshold {S : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → J → Dual K (J → K)} {x : J → K} (hx : x ≠ 0)
    (hi : ∀ (v : InfinitePlace K) i, L v.val i x ≠ 0)
    (hf : ∀ v ∈ S, ∀ i, L v.val i x ≠ 0) (δ : ℝ) :
    approxProd S L x ≤ mulHeight x ^ (-(Fintype.card J : ℝ) - δ) ↔
    formsSum S L x + (Fintype.card J:ℝ)*outside S x ≤ -δ*logHeight x := by
  obtain ⟨h,e⟩ := log_approx hx hi hf
  rw [← Real.log_le_log_iff h (Real.rpow_pos_of_pos (mulHeight_pos _) _),
    e,Real.log_rpow (mulHeight_pos _),← logHeight_eq_log_mulHeight]
  constructor <;> intro h <;> linarith

def Nondegenerate (X : ℕ → J → K) :=
  ∀ f : Dual K (J → K), f ≠ 0 → ∀ᶠ n : ℕ in atTop, f (X n) ≠ 0

omit [NumberField K] [Fintype J] in
theorem avoid_spaces {X : ℕ → J → K} (hX : Nondegenerate X)
    {T : Finset (Submodule K (J → K))} (hT : ∀ W ∈ T, W ≠ ⊤) :
    ∀ᶠ n : ℕ in atTop, ∀ W ∈ T, X n ∉ W := by
  apply T.eventually_all.mpr
  intro W hW
  obtain ⟨f,hf,h⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr (hT W hW))
  filter_upwards [hX f hf] with n hn
  exact fun hmem => hn (h hmem)

theorem fixed_bound [Nontrivial J] (st : FixedST K) {S : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → J → Dual K (J → K)} {X : ℕ → J → K}
    (hi : ∀ v : InfinitePlace K, LinearIndependent K (L v.val))
    (hf : ∀ v ∈ S, LinearIndependent K (L v.val))
    (hX : Nondegenerate X) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, -δ*logHeight (X n) <
      formsSum S L (X n) + (Fintype.card J:ℝ)*outside S (X n) := by
  obtain ⟨T,hT,h⟩ := st J S L hi hf δ hδ
  have h₁ : ∀ᶠ n : ℕ in atTop, ∀ (v : InfinitePlace K) i, L v.val i (X n) ≠ 0 :=
    eventually_all.mpr fun v => eventually_all.mpr fun i => hX _ ((hi v).ne_zero i)
  have h₂ : ∀ᶠ n : ℕ in atTop, ∀ v ∈ S, ∀ i, L v.val i (X n) ≠ 0 :=
    S.eventually_all.mpr fun v hv => eventually_all.mpr fun i => hX _ ((hf v hv).ne_zero i)
  filter_upwards [avoid_spaces hX hT,h₁,h₂] with n hn hi' hf'
  have hx : X n ≠ 0 := by
    intro h0
    apply hi' (Classical.arbitrary _) (Classical.arbitrary _)
    rw [h0,map_zero]
  by_contra! hle
  obtain ⟨W,hw,hm⟩ := h _ hx ((threshold hx hi' hf' δ).mpr hle)
  exact hn W hw hm

def outsidePlus (S : Finset (FinitePlace K)) (x : J → K) :=
  (∑ᶠ v : FinitePlace K, max 0 (Real.log (supNorm v.val x))) -
    ∑ v ∈ S, max 0 (Real.log (supNorm v.val x))

theorem outside_le [Nonempty J] (S : Finset (FinitePlace K)) {x : J → K}
    (hx : ∀ j, x j ≠ 0) : outside S x ≤ outsidePlus S x := by
  classical
  have hm : Function.HasFiniteMulSupport (fun v : FinitePlace K => supNorm v.val x) :=
    Function.HasFiniteMulSupport.iSup (f := fun j (v : FinitePlace K) => v (x j))
      fun j => FinitePlace.hasFiniteMulSupport (hx j)
  let T := hm.toFinset ∪ S
  have hs : S ⊆ T := Finset.subset_union_right
  have h (v : FinitePlace K) (hv : v ∉ T) : supNorm v.val x = 1 := by
    by_contra hne
    exact hv (Finset.mem_union_left _ (hm.mem_toFinset.mpr hne))
  have e (f : ℝ → ℝ) (hf : f 1 = 0) :
      (∑ᶠ v : FinitePlace K, f (supNorm v.val x)) - ∑ v ∈ S, f (supNorm v.val x) =
        ∑ v ∈ T \ S, f (supNorm v.val x) := by
    rw [finsum_eq_sum_of_support_subset _ (s := T), ← Finset.sum_sdiff hs]
    · ring
    · intro v hv
      by_contra h0
      exact hv ((congrArg f (h v h0)).trans hf)
  unfold outside outsidePlus
  rw [e Real.log Real.log_one,e (fun t => max 0 (Real.log t)) (by simp)]
  exact Finset.sum_le_sum fun _ _ => le_max_right _ _

omit [NumberField K] in
theorem coordinates {X : ℕ → J → K} (hX : Nondegenerate X) :
    ∀ᶠ n : ℕ in atTop, ∀ j, X n j ≠ 0 := by
  apply eventually_all.mpr
  intro j
  apply hX (LinearMap.proj j)
  intro h
  have h' := DFunLike.congr_fun h (fun _ => (1:K))
  exact one_ne_zero h'

/-- A fixed family gives a lower bound relative to the actual observation times.
The output here still uses raw (unnormalised) local logs. -/
theorem fixed_average [Nontrivial J] (st : FixedST K) {S : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → J → Dual K (J → K)} {X : ℕ → J → K}
    (hi : ∀ v : InfinitePlace K, LinearIndependent K (L v.val))
    (hf : ∀ v ∈ S, LinearIndependent K (L v.val))
    (hX : Nondegenerate X) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hout : Sublinear m (fun n => outsidePlus S (X n)))
    (hh : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, logHeight (X n) / (m n:ℝ) ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, -ε ≤ formsSum S L (X n) / (m n:ℝ) := by
  obtain ⟨C,hC,hc⟩ := hh
  let δ := (ε/2)/C
  have hδ : 0 < δ := by unfold δ; positivity
  have ho : Tendsto (fun n => (Fintype.card J:ℝ) * (outsidePlus S (X n) / (m n:ℝ)))
      atTop (𝓝 0) := by simpa using (show Tendsto _ _ _ from hout).const_mul (Fintype.card J:ℝ)
  filter_upwards [hm.eventually (eventually_gt_atTop 0),fixed_bound st hi hf hX hδ,hc,
    coordinates hX,ho.eventually (gt_mem_nhds (half_pos hε))] with n hn h₀ h₁ hx h₂
  have hp : (0:ℝ) < m n := by exact_mod_cast hn
  have h₃ := div_lt_div_of_pos_right h₀ hp
  rw [add_div,mul_div_assoc,mul_div_assoc] at h₃
  have h₄ : (Fintype.card J:ℝ)*(outside S (X n)/(m n:ℝ)) < ε/2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (outside_le S hx) hp.le) (by positivity)) h₂
  have h₅ : δ * (logHeight (X n)/(m n:ℝ)) ≤ ε/2 :=
    (mul_le_mul_of_nonneg_left h₁ hδ.le).trans_eq (div_mul_cancel₀ _ hC.ne')
  linarith

/-- Polynomial growth guarantees a favourable step for each error tolerance. -/
theorem small_growth (s : ℕ → ℕ) (h0 : 0 < s 0) (D : ℕ)
    (hp : ∀ u, s u ≤ (u+1)^D) {a : ℝ} (ha : 0 < a) :
    ∃ u, (s (u+1):ℝ) - s u < a * s u := by
  by_contra! h
  let b := 1+a
  have hb : 1 < b := by unfold b; linarith
  have hge (u : ℕ) : b^u ≤ (s u:ℝ) := by
    induction u with
    | zero => rw [pow_zero]; exact_mod_cast h0
    | succ u ih =>
      rw [pow_succ]
      refine (mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ b)).trans ?_
      unfold b
      linarith [h u]
  obtain ⟨u,hu,he⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_pow_const_div_const_pow_of_one_lt D hb).eventually
      (gt_mem_nhds (inv_pos.mpr (by linarith : 0 < b))))).exists
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
  have hh : ((j+1:ℕ):ℝ)^D < b^j := by
    have ht := (div_lt_iff₀ (by positivity : 0 < b^(j+1))).mp he
    rwa [pow_succ,mul_left_comm,inv_mul_cancel₀ (by linarith : b ≠ 0),mul_one] at ht
  exact hh.not_ge ((show ((j+1:ℕ):ℝ)^D ≥ s j by exact_mod_cast hp j) |>.trans' (hge j))

/-- Indexing by places, with the given finite set and all infinite places. -/
abbrev Place (S : Finset (FinitePlace K)) := InfinitePlace K ⊕ ↥S

def absolute {S : Finset (FinitePlace K)} : Place S → AbsoluteValue K ℝ :=
  Sum.elim (fun v => v.val) (fun v => v.val.val)

def weight {S : Finset (FinitePlace K)} : Place S → ℝ :=
  Sum.elim (fun v => (v.mult:ℝ)) (fun _ => 1)

def localLog {S : Finset (FinitePlace K)} (v : Place S) (x : K) : ℝ :=
  weight v * Real.log (absolute v x) / (Module.finrank ℚ K:ℝ)

def rowLog {S : Finset (FinitePlace K)}
    (L : AbsoluteValue K ℝ → J → Dual K (J → K))
    (X : ℕ → J → K) (m : ℕ → ℕ) (v : Place S) (i : J) (n : ℕ) :=
  localLog v (L (absolute v) i (X n)) / (m n:ℝ)

theorem localSum_eq (S : Finset (FinitePlace K)) (f : AbsoluteValue K ℝ → ℝ) :
    localSum S f = ∑ v : Place S, weight v * f (absolute v) := by
  rw [Fintype.sum_sum_type]
  simp only [weight,absolute,Sum.elim_inl,Sum.elim_inr,one_mul,localSum]
  congr 1
  exact (Finset.sum_attach S (fun v => f v.val)).symm.trans (by simp)

theorem rowLog_sum {S : Finset (FinitePlace K)}
    (L : AbsoluteValue K ℝ → J → Dual K (J → K))
    (X : ℕ → J → K) (m : ℕ → ℕ) (n : ℕ) :
    (∑ v : Place S, ∑ i, rowLog L X m v i n) =
      formsSum S L (X n) / (m n:ℝ) / (Module.finrank ℚ K:ℝ) := by
  rw [formsSum,localSum_eq,div_right_comm]
  simp only [rowLog,localLog,Finset.mul_sum,Finset.sum_div]

theorem normalized_average [Nontrivial J] (st : FixedST K) {S : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → J → Dual K (J → K)} {X : ℕ → J → K}
    (hind : ∀ v : Place S, LinearIndependent K (L (absolute v)))
    (hX : Nondegenerate X) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hout : Sublinear m (fun n => outsidePlus S (X n)))
    (hh : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, logHeight (X n) / (m n:ℝ) ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, -ε ≤ ∑ v : Place S, ∑ i, rowLog L X m v i n := by
  have hd : (0:ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have h := fixed_average st (S := S) (L := L) (fun v => hind (.inl v))
    (fun v hv => hind (.inr ⟨v,hv⟩)) hX hm hout hh (mul_pos hε hd)
  filter_upwards [h] with n hn
  rw [rowLog_sum,le_div_iff₀ hd,neg_mul]
  exact hn

/-- Dimension one needs no exceptional-subspace input. -/
theorem one_coordinate {S : Finset (FinitePlace K)} {x : ℕ → K}
    {m : ℕ → ℕ} (hx : ∀ᶠ n : ℕ in atTop, x n ≠ 0)
    (hout : Sublinear m (fun n => outsidePlus S (fun _ : Unit => x n)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, -ε ≤ ∑ v : Place S, localLog v (x n) / (m n:ℝ) := by
  have hd : (0:ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  filter_upwards [hx,hout.eventually (gt_mem_nhds (mul_pos hε hd))] with n hn he
  let z : Unit → K := fun _ => x n
  have hz : z ≠ 0 := fun h => hn (congrFun h ())
  have h := height_split S hz
  rw [logHeight_eq_zero_of_subsingleton, localSum_eq] at h
  have hs (v : AbsoluteValue K ℝ) : supNorm v z = v (x n) := by simp [supNorm,z]
  simp only [hs] at h
  have hl := div_le_div_of_nonneg_right (outside_le S (x := z) (fun _ => hn))
    (Nat.cast_nonneg (α := ℝ) (m n))
  have hu : outside S z / (m n:ℝ) < ε * (Module.finrank ℚ K:ℝ) := hl.trans_lt he
  simp only [localLog,← Finset.sum_div]
  rw [div_right_comm,le_div_iff₀ hd,neg_mul]
  have e : (∑ v : Place S, weight v * Real.log (absolute v (x n))) = - outside S z := by linarith
  rw [e,neg_div]
  exact neg_le_neg hu.le

variable {ι ν : Type} [Fintype ι] [Fintype ν]

abbrev Augmented (ι : Type) (s r : ℕ) := (ι × Fin s) ⊕ Fin r

/-- A fixed form for each multiplied row, with additional coordinate
forms completing a basis. This statement requires no subspace theorem. -/
theorem sum_comparison {s r : ℕ} {C : ℝ}
    {F : ν → Augmented ι s r → ℕ → ℝ} {G : ν → ι → ℕ → ℝ}
    (hmain : ∀ v i j, Tendsto (fun n => F v (.inl (i,j)) n - G v i n) atTop (𝓝 0))
    (hmore : ∀ v j, ∀ᶠ n : ℕ in atTop, F v (.inr j) n ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (∑ v, ∑ j, F v j n) ≤ (s:ℝ)*(∑ v, ∑ i, G v i n) +
      (Fintype.card ν:ℝ)*r*C + ε := by
  have he : Tendsto (fun n => ∑ v, ∑ i, ∑ j, (F v (.inl (i,j)) n - G v i n))
      atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum Finset.univ (fun v _ =>
      tendsto_finsetSum Finset.univ (fun i _ =>
        tendsto_finsetSum Finset.univ (fun j _ => hmain v i j))))
  filter_upwards [he.eventually (gt_mem_nhds hε),eventually_all.mpr
    (fun v => eventually_all.mpr (hmore v))] with n hn hm
  have ht : (∑ v, ∑ j, F v (.inr j) n) ≤ ∑ _v : ν, ∑ _j : Fin r, C :=
    Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun j _ => hm v j
  change (∑ v, ∑ i, ∑ j, (F v (.inl (i,j)) n - G v i n)) < ε at hn
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    Fintype.card_fin,← Finset.mul_sum] at hn ht
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Finset.sum_add_distrib]
  linarith

/-- One expansion, before choosing a favourable growth step.
Each old coordinate is repeated s times, up to vanishing local-log errors. -/
def Expansion (S : Finset (FinitePlace K)) (m : ℕ → ℕ)
    (G : Place S → ι → ℕ → ℝ) (s r : ℕ) (C : ℝ) : Prop :=
  ∃ (L : AbsoluteValue K ℝ → Augmented ι s r → Dual K (Augmented ι s r → K))
    (X : ℕ → Augmented ι s r → K),
    (∀ v : Place S, LinearIndependent K (L (absolute v))) ∧
    Nondegenerate X ∧
    Sublinear m (fun n => outsidePlus S (X n)) ∧
    (∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, logHeight (X n) / (m n:ℝ) ≤ B) ∧
    (∀ v i j, Tendsto (fun n => rowLog L X m v (.inl (i,j)) n - G v i n) atTop (𝓝 0)) ∧
    ∀ (v : Place S) j, ∀ᶠ n : ℕ in atTop, rowLog L X m v (.inr j) n ≤ C

/-- Uniformity in the growth step is required only for the cost of each
added row, not for the height bound on the augmented vector. -/
def Expansions (S : Finset (FinitePlace K)) (m : ℕ → ℕ)
    (G : Place S → ι → ℕ → ℝ) : Prop :=
  ∃ (s : ℕ → ℕ) (D : ℕ) (C : ℝ), 0 < C ∧ (∀ u, 0 < s u) ∧
    (∀ u, s u ≤ (u+1)^D) ∧ Monotone s ∧
    ∀ u, Expansion S m G (s u) (Fintype.card ι * (s (u+1) - s u)) C

theorem lower_of_expansions [Nontrivial ι] (st : FixedST K) {S : Finset (FinitePlace K)}
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {G : Place S → ι → ℕ → ℝ}
    (hG : Expansions S m G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, -ε ≤ ∑ v, ∑ i, G v i n := by
  obtain ⟨s,D,C,hC,hs,hpoly,hmono,h⟩ := hG
  let T := (Fintype.card (Place S):ℝ) * (Fintype.card ι:ℝ) * C
  have hT : 0 < T := by unfold T; positivity
  obtain ⟨u,hu⟩ := small_growth s (hs 0) D hpoly (div_pos (half_pos hε) hT)
  let r := Fintype.card ι * (s (u+1) - s u)
  have hsu : (0:ℝ) < s u := by exact_mod_cast hs u
  have hcost : (Fintype.card (Place S):ℝ) * r * C ≤ ε/2 * s u := by
    have hc := mul_le_mul_of_nonneg_right hu.le hT.le
    rw [mul_right_comm _ _ T, div_mul_cancel₀ _ hT.ne'] at hc
    unfold T at hc
    unfold r
    rw [Nat.cast_mul,Nat.cast_sub (hmono (Nat.le_succ u))]
    linarith
  obtain ⟨L,X,hL,hX,ho,hh,hmain,hmore⟩ := h u
  let : NeZero (s u) := ⟨(hs u).ne'⟩
  have hδ : 0 < ε/4 * s u := by positivity
  filter_upwards [normalized_average st hL hX hm ho hh hδ,
    sum_comparison hmain hmore hδ] with n h₁ h₂
  apply le_of_mul_le_mul_left _ hsu
  linarith

theorem moving_lower {E V : Type} [Field E] [AddCommGroup V] [Module E V]
    [Nontrivial ι] (st : FixedST K) {S : Finset (FinitePlace K)}
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (L : Place S → V → ℕ → ℝ)
    (expand : ∀ rows : Place S → ι → V, (∀ v, LinearIndependent E (rows v)) →
      Expansions S m (fun v i => L v (rows v i))) :
    MovingLower E L ι :=
  fun rows hi _ hε => lower_of_expansions st hm (expand rows hi) hε

section Algebra
variable {E V : Type} [Field E] [AddCommGroup V] [Module K V] [Module E V]
    [Algebra K E] [IsScalarTower K E V]

omit [NumberField K] in
theorem multiplied_independent {a : J → E} {x : ι → V} (ha : LinearIndependent K a)
    (hx : LinearIndependent E x) :
    LinearIndependent K (fun p : ι × J => a p.2 • x p.1) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc p
  rw [Fintype.sum_prod_type] at hc
  have h : (∑ i, (∑ j, c (i,j) • a j) • x i) = 0 := by
    simpa only [Finset.sum_smul,smul_assoc] using hc
  have he := Fintype.linearIndependent_iff.mp hx _ h p.1
  exact Fintype.linearIndependent_iff.mp ha _ he p.2

/- Complete by actual members of a prescribed basis, retaining the
original indexing of the independent family. -/
omit [NumberField K] [Module E V] [Algebra K E] [IsScalarTower K E V] in
theorem complete {a : ι → V} (ha : LinearIndependent K a) (b : Basis J K V)
    {r : ℕ} (hcard : Fintype.card ι + r = Fintype.card J) :
    ∃ y : Fin r → J, LinearIndependent K (Sum.elim a (fun j => b (y j))) := by
  classical
  let s := Set.range a
  let t := s ∪ Set.range b
  have hs : LinearIndepOn K id s := ha.linearIndepOn_id
  have ht : s ⊆ t := Set.subset_union_left
  have hspan : ⊤ ≤ Submodule.span K t :=
    b.span_eq.ge.trans (Submodule.span_mono Set.subset_union_right)
  let T := hs.extend ht
  let B := Basis.extendLe hs ht hspan
  have hsT : s ⊆ T := hs.subset_extend ht
  have hTs : T ⊆ t := hs.extend_subset ht
  have hfin : T.Finite := ((Set.finite_range a).union (Set.finite_range b)).subset hTs
  let : Fintype T := hfin.fintype
  let : Fintype ↥(T \ s) := hfin.sdiff.fintype
  let e : ι ⊕ ↥(T \ s) ≃ ↥T :=
    (Equiv.sumCongr (Equiv.ofInjective a ha.injective) (Equiv.refl _)).trans
      (Equiv.Set.sumDiffSubset hsT)
  have he : Fintype.card ↥(T \ s) = r := by
    have h := Fintype.card_congr e
    rw [Fintype.card_sum,← Module.finrank_eq_card_basis B,Module.finrank_eq_card_basis b] at h
    exact Nat.add_left_cancel (h.trans hcard.symm)
  let g : Fin r ≃ ↥(T \ s) := Fintype.equivOfCardEq (by rw [Fintype.card_fin,he])
  have hmem (j : Fin r) : (g j).val ∈ Set.range b :=
    (hTs (g j).property.1).resolve_left (g j).property.2
  choose y hy using hmem
  let f := (Equiv.sumCongr (Equiv.refl ι) g).trans e
  have hx : Sum.elim a (fun j => b (y j)) = B ∘ f := by
    unfold B
    rw [Basis.coe_extendLe]
    funext p
    cases p with
    | inl i => rfl
    | inr j => exact hy j
  exact ⟨y, hx ▸ B.linearIndependent.comp f f.injective⟩

omit [NumberField K] [Module E V] [Algebra K E] [IsScalarTower K E V] in
theorem fixed_forms {a : ι → V} {x : J → V}
    (ha : LinearIndependent K a)
    (hmem : ∀ i, a i ∈ Submodule.span K (Set.range x))
    {r : ℕ} (hcard : Fintype.card ι + r = Fintype.card J) :
    ∃ L : ι ⊕ Fin r → Dual K (J → K), LinearIndependent K L ∧
      (∀ (i : ι) (f : Dual K V), L (.inl i) (fun j => f (x j)) = f (a i)) ∧
      ∀ j, ∃ k, ∀ y : J → K, L (.inr j) y = y k := by
  classical
  let b := (Pi.basisFun K J).dualBasis
  let P := b.constr K x
  have h (i : ι) : ∃ l : Dual K (J → K), P l = a i := by
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hmem i)
    exact ⟨∑ j, c j • b j, by simpa only [map_sum,map_smul,P,Basis.constr_basis] using hc⟩
  choose l hl using h
  have hind : LinearIndependent K l := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    apply Fintype.linearIndependent_iff.mp ha c
    simpa only [map_sum,map_smul,hl,map_zero] using congrArg P hc
  obtain ⟨y,hy⟩ := complete hind b hcard
  refine ⟨_,hy,?_,fun j => ⟨y j, fun v => ?_⟩⟩
  · intro i f
    change l i _ = _
    rw [← hl i]
    have e : (LinearMap.applyₗ (R := K) (fun j => f (x j))) = f.comp P := by
      apply b.ext
      intro j
      rw [LinearMap.comp_apply]; unfold P; rw [Basis.constr_basis]; simp [b]
    exact DFunLike.congr_fun e (l i)
  · simp [b]

omit [NumberField K] [Module E V] [Algebra K E] [IsScalarTower K E V] in
theorem nondegenerate_of_independent {x : J → V} (hx : LinearIndependent K x)
    (ev : ℕ → Dual K V) (hev : ∀ a : V, a ≠ 0 → ∀ᶠ n : ℕ in atTop, ev n a ≠ 0) :
    Nondegenerate (fun n j => ev n (x j)) := by
  classical
  intro f hf
  let b := (Pi.basisFun K J).dualBasis
  let y : V := ∑ j, b.repr f j • x j
  have h : y ≠ 0 := by
    intro h
    have hz := Fintype.linearIndependent_iff.mp hx _ h
    apply hf
    rw [← b.sum_repr f]
    simp [hz]
  filter_upwards [hev y h] with n hn
  have e : f (fun j => ev n (x j)) = ev n y := by
    conv_lhs => rw [← b.sum_repr f]
    simp [y,b,LinearMap.sum_apply]
  exact e ▸ hn

end Algebra
section Multipliers
variable {E : Type} [Field E] [Algebra K E]

/-- A box of exponents gives the same one-step closure needed from the
total-degree filtration, with the simple bound (u+1)^D. -/
def monomials (a : J → E) (u : ℕ) (e : J → Fin (u+1)) := ∏ j, a j ^ (e j).val

def powers (K : Type) [Field K] [Algebra K E] (a : J → E) (u : ℕ) : Submodule K E :=
  Submodule.span K (Set.range (monomials a u))

omit [NumberField K] in
theorem powers_finite (a : J → E) (u : ℕ) : Module.Finite K (powers K a u) :=
  Module.Finite.span_of_finite K (Set.finite_range _)

omit [NumberField K] in
theorem powers_pos (a : J → E) (u : ℕ) : 0 < Module.finrank K (powers K a u) := by
  let := powers_finite (K := K) a u
  have h : (1:E) ∈ powers K a u := Submodule.subset_span
    ⟨fun _ => 0,by simp [monomials]⟩
  exact Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨1,h⟩,fun hz => one_ne_zero (congrArg Subtype.val hz)⟩

omit [NumberField K] in
theorem powers_poly (a : J → E) (u : ℕ) :
    Module.finrank K (powers K a u) ≤ (u+1)^(Fintype.card J) := by
  classical
  exact (finrank_range_le_card (R := K) (monomials a u)).trans_eq
    (by rw [Fintype.card_fun,Fintype.card_fin])

omit [NumberField K] in
theorem powers_mono (a : J → E) : Monotone (fun u => Module.finrank K (powers K a u)) := by
  intro u v h
  let := powers_finite (K := K) a v
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro _ ⟨e,rfl⟩
  exact ⟨fun j => ⟨(e j).val,(e j).isLt.trans_le (Nat.succ_le_succ h)⟩,rfl⟩

omit [NumberField K] in
theorem powers_step (a : J → E) (u : ℕ) (i : J) {x : E} (hx : x ∈ powers K a u) :
    x * a i ∈ powers K a (u+1) := by
  classical
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨e,rfl⟩ := hy
    let g : J → Fin (u+1+1) := fun j => ⟨(e j).val + (if i = j then 1 else 0),by
      have := (e j).isLt
      split <;> omega⟩
    apply Submodule.subset_span
    refine ⟨g,?_⟩
    simp only [monomials,g,pow_add,Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x y _ _ h₁ h₂ => rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
  | smul c x _ h =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ c h

def multiplier (K : Type) [Field K] [Algebra K E] (a : J → E) (u : ℕ)
    (i : Fin (Module.finrank K (powers K a u))) : E :=
  let := powers_finite (K := K) a u
  (Module.finBasis K (powers K a u) i).val

omit [NumberField K] in
theorem multiplier_independent (a : J → E) (u : ℕ) :
    LinearIndependent K (multiplier K a u) := by
  let := powers_finite (K := K) a u
  exact (Module.finBasis K (powers K a u)).linearIndependent.map' (powers K a u).subtype
    (Submodule.ker_subtype _)

omit [NumberField K] in
theorem multiplier_mem (a : J → E) (u : ℕ) (i : Fin (Module.finrank K (powers K a u))) :
    multiplier K a u i ∈ powers K a u := by
  let := powers_finite (K := K) a u
  exact (Module.finBasis K (powers K a u) i).property

omit [NumberField K] in
theorem multiplier_spans (a : J → E) (u : ℕ) {x : E} (hx : x ∈ powers K a u) :
    x ∈ Submodule.span K (Set.range (multiplier K a u)) := by
  let := powers_finite (K := K) a u
  let b := Module.finBasis K (powers K a u)
  apply (Submodule.mem_span_range_iff_exists_fun K).mpr
  refine ⟨fun j => b.repr ⟨x,hx⟩ j, ?_⟩
  have he := congrArg (powers K a u).subtype (b.sum_repr ⟨x,hx⟩)
  rw [map_sum] at he
  simp only [map_smul] at he
  exact he

variable {V : Type} [AddCommGroup V] [Module K V] [Module E V] [IsScalarTower K E V]

omit [NumberField K] in
theorem multiplied_mem (a : J → E) (u : ℕ) (b : Basis ι E V) (w : V)
    (h : ∀ i, b.repr w i ∈ Set.range a) (j : Fin (Module.finrank K (powers K a u))) :
    multiplier K a u j • w ∈ Submodule.span K (Set.range
      (fun p : ι × Fin (Module.finrank K (powers K a (u+1))) =>
        multiplier K a (u+1) p.2 • b p.1)) := by
  conv_rhs => rw [← b.sum_repr w]
  rw [Finset.smul_sum]
  apply Submodule.sum_mem
  intro i _
  rw [smul_smul]
  obtain ⟨k,hk⟩ := h i
  rw [← hk]
  have hm := multiplier_spans a (u+1) (powers_step a u k (multiplier_mem (K := K) a u j))
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hm
  rw [← hc,Finset.sum_smul]
  apply Submodule.sum_mem
  intro t _
  rw [smul_assoc]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i,t),rfl⟩)

end Multipliers
theorem different_kinds (v : InfinitePlace K) (w : FinitePlace K) : v.val ≠ w.val := by
  intro e
  have h : v (1 + 1) ≤ 1 := by
    change v.val (1 + 1) ≤ 1
    rw [e]
    simpa [FinitePlace.coe_apply] using w.add_le 1 1
  have h₂ : v (1 + 1) = 2 := by simpa [one_add_one_eq_two] using v.map_natCast 2
  linarith

theorem absolute_injective (S : Finset (FinitePlace K)) :
    Function.Injective (absolute (S := S)) := by
  rintro (v | v) (w | w) h
  · exact congrArg Sum.inl (Subtype.ext h)
  · exact (different_kinds v w.val h).elim
  · exact (different_kinds w v.val h.symm).elim
  · exact congrArg Sum.inr (Subtype.ext (Subtype.ext h))

section Realization
variable {E V : Type} [Field E] [AddCommGroup V] [Module K V] [Module E V]
    [Algebra K E] [IsScalarTower K E V]

def observed {S : Finset (FinitePlace K)} (ev : ℕ → Dual K V) (m : ℕ → ℕ)
    (v : Place S) (x : V) (n : ℕ) := localLog v (ev n x) / (m n:ℝ)

theorem expansions_of_bounds (S : Finset (FinitePlace K)) (m : ℕ → ℕ)
    (b : Basis ι E V) (ev : ℕ → Dual K V)
    (hev : ∀ a : V, a ≠ 0 → ∀ᶠ n : ℕ in atTop, ev n a ≠ 0)
    (hmul : ∀ (v : Place S) (a : E) (w : V), a ≠ 0 → w ≠ 0 →
      Tendsto (fun n => observed ev m v (a • w) n - observed ev m v w n) atTop (𝓝 0))
    (hbase : ∃ C : ℝ, 0 < C ∧ ∀ (v : Place S) i, ∀ᶠ n : ℕ in atTop,
      observed ev m v (b i) n ≤ C)
    (hb : ∀ (J : Type) [Fintype J] [Nonempty J] (f : J → ι) (a : J → E), (∀ j, a j ≠ 0) →
      Sublinear m (fun n => outsidePlus S (fun j => ev n (a j • b (f j)))) ∧
      ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop,
        logHeight (fun j => ev n (a j • b (f j))) / (m n:ℝ) ≤ B)
    [Nonempty ι] (rows : Place S → ι → V)
    (hrow : ∀ v, LinearIndependent E (rows v)) :
    Expansions S m (fun v i => observed ev m v (rows v i)) := by
  classical
  obtain ⟨C,hC,hbase⟩ := hbase
  let A : Place S × ι × ι → E := fun p => b.repr (rows p.1 p.2.1) p.2.2
  let s := fun u => Module.finrank K (powers K A u)
  refine ⟨s, Fintype.card (Place S × ι × ι),C+1,by positivity,powers_pos A,
    powers_poly A,powers_mono A,?_⟩
  intro u
  let r := Fintype.card ι * (s (u+1) - s u)
  let J := Augmented ι (s u) r
  have hc : Fintype.card (ι × Fin (s u)) + r = Fintype.card J := by
    simp [J,Augmented]
  let e : J ≃ ι × Fin (s (u+1)) := Fintype.equivOfCardEq (by
    rw [← hc,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    unfold r
    rw [← Nat.mul_add,Nat.add_sub_of_le (powers_mono A (Nat.le_succ u))])
  let x : J → V := fun j => multiplier K A (u+1) (e j).2 • b (e j).1
  let X : ℕ → J → K := fun n j => ev n (x j)
  have ind : LinearIndependent K x :=
    (multiplied_independent (multiplier_independent A (u+1)) b.linearIndependent).comp
      e e.injective
  let a : Place S → ι × Fin (s u) → V := fun v p =>
    multiplier K A u p.2 • rows v p.1
  have hspan (v : Place S) (p : ι × Fin (s u)) : a v p ∈ Submodule.span K (Set.range x) := by
    unfold x
    rw [show (fun j : J => multiplier K A (u+1) (e j).2 • b (e j).1) =
      (fun p : ι × Fin (s (u+1)) => multiplier K A (u+1) p.2 • b p.1) ∘ e from rfl,
      e.surjective.range_comp]
    exact multiplied_mem A u b (rows v p.1) (fun i => ⟨(v,p.1,i),rfl⟩) p.2
  have forms (v : Place S) := fixed_forms (a := a v) (x := x)
    (multiplied_independent (multiplier_independent A u) (hrow v)) (hspan v) hc
  choose F hI hmain hmore using forms
  let L := Function.extend absolute F (fun _ _ => 0)
  have he (v : Place S) : L (absolute v) = F v :=
    (absolute_injective S).extend_apply _ _ _
  let : NeZero (s u) := ⟨(powers_pos A u).ne'⟩
  obtain ⟨ho,hh⟩ := hb J (fun j => (e j).1) (fun j => multiplier K A (u+1) (e j).2)
    (fun j => (multiplier_independent (K := K) A (u+1)).ne_zero _)
  refine ⟨L,X,fun v => he v ▸ hI v,nondegenerate_of_independent ind ev hev,ho,hh,?_,?_⟩
  · intro v i j
    have eq (n : ℕ) : rowLog L X m v (.inl (i,j)) n =
        observed ev m v (multiplier K A u j • rows v i) n := by
      rw [rowLog,he]
      exact congrArg (fun y => localLog v y / (m n:ℝ)) (hmain v (i,j) (ev n))
    simp only [eq]
    exact hmul v _ _ ((multiplier_independent (K := K) A u).ne_zero j) ((hrow v).ne_zero i)
  · intro v j
    obtain ⟨k,hk⟩ := hmore v j
    have h₁ := hmul v _ (b (e k).1)
      ((multiplier_independent (K := K) A (u+1)).ne_zero (e k).2) (b.ne_zero _)
    filter_upwards [hbase v (e k).1, h₁.eventually (gt_mem_nhds zero_lt_one)] with n hn hg
    rw [rowLog,he,hk]
    change observed ev m v (x k) n ≤ C + 1
    change observed ev m v (x k) n - observed ev m v (b (e k).1) n < 1 at hg
    linarith

end Realization
section Heights

theorem units_off_finite {x : J → K} (hx : ∀ j, x j ≠ 0) :
    ∃ T : Finset (FinitePlace K), ∀ v ∉ T, ∀ j, v.val (x j) = 1 := by
  classical
  have h := Set.finite_iUnion (fun j => FinitePlace.hasFiniteMulSupport (hx j))
  refine ⟨h.toFinset,fun v hv j => ?_⟩
  by_contra hn
  exact hv (h.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨j,hn⟩))

theorem height_on {T : Finset (FinitePlace K)} {x : K}
    (h : ∀ v ∉ T, v.val x = 1) :
    logHeight₁ x = localSum T (fun v => Real.posLog (v x)) := by
  rw [NumberField.logHeight₁_eq,localSum]
  simp only [FinitePlace.coe_apply,InfinitePlace.coe_apply]
  congr 1
  apply finsum_eq_sum_of_support_subset
  intro v hv
  by_contra h0
  exact hv (by change Real.posLog (v.val x) = 0; rw [h v h0,Real.posLog_one])

omit [NumberField K] in
theorem norm_attained [Nonempty J] (v : AbsoluteValue K ℝ) (x : J → K) :
    ∃ j, v (x j) = supNorm v x := exists_eq_ciSup_of_finite

omit [NumberField K] in
theorem pos_norm_le [Nonempty J] (v : AbsoluteValue K ℝ) (x : J → K) :
    Real.posLog (supNorm v x) ≤ ∑ j, Real.posLog (v (x j)) := by
  obtain ⟨j,h⟩ := norm_attained v x
  rw [← h]
  exact Finset.single_le_sum (f := fun i => Real.posLog (v (x i))) (fun _ _ => Real.posLog_nonneg) (Finset.mem_univ j)

theorem outside_on [Nonempty J] {S T : Finset (FinitePlace K)} [DecidableEq (FinitePlace K)]
    (hs : S ⊆ T) {x : J → K} (h : ∀ v ∉ T, ∀ j, v.val (x j) = 1) :
    outsidePlus S x = ∑ v ∈ T \ S, Real.posLog (supNorm v.val x) := by
  unfold outsidePlus
  rw [finsum_eq_sum_of_support_subset _ (s := T),← Finset.sum_sdiff hs]
  · exact add_sub_cancel_right ..
  · intro v hv
    by_contra h0
    obtain ⟨j,hj⟩ := norm_attained v.val x
    exact hv (by change max 0 (Real.log (supNorm v.val x)) = 0; rw [← hj,h v h0 j,Real.log_one,max_self])

theorem height_le_sum [Nonempty J] {x : J → K} (hx : ∀ j, x j ≠ 0) :
    logHeight x ≤ ∑ j, logHeight₁ (x j) := by
  obtain ⟨T,hT⟩ := units_off_finite hx
  have hx' : x ≠ 0 := fun e => hx (Classical.arbitrary _) (congrFun e _)
  have he : outside T x = 0 := by
    unfold outside
    rw [finsum_eq_sum_of_support_subset _ (s := T),sub_self]
    intro v hv
    by_contra h0
    obtain ⟨j,hj⟩ := norm_attained v.val x
    exact hv (by change Real.log (supNorm v.val x) = 0; rw [← hj,hT v h0 j,Real.log_one])
  rw [height_split T hx',he,add_zero,
    Finset.sum_congr rfl (fun j _ => height_on (T := T) (x := x j) (fun v hv => hT v hv j))]
  simp only [localSum,Finset.sum_add_distrib]
  have h (v : AbsoluteValue K ℝ) : Real.log (supNorm v x) ≤ ∑ j, Real.posLog (v (x j)) :=
    (le_max_right _ _).trans (pos_norm_le v x)
  apply add_le_add
  · rw [Finset.sum_comm (s := (Finset.univ : Finset J))]
    apply Finset.sum_le_sum
    intro v _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h _) (by positivity)
  · rw [Finset.sum_comm (s := (Finset.univ : Finset J))]
    exact Finset.sum_le_sum (fun v _ => h _)

theorem localSum_nonneg (S : Finset (FinitePlace K))
    {f : AbsoluteValue K ℝ → ℝ} (hf : ∀ v, 0 ≤ f v) : 0 ≤ localSum S f :=
  add_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (hf _))
    (Finset.sum_nonneg fun _ _ => hf _)

theorem abs_local_le {S : Finset (FinitePlace K)} (v : Place S)
    {x : K} (hx : x ≠ 0) :
    |localLog v x| ≤ logHeight₁ x / (Module.finrank ℚ K:ℝ) := by
  classical
  have hu (y : K) (hy : y ≠ 0) :
      weight v * Real.log (absolute v y) ≤ logHeight₁ y := by
    obtain ⟨T,hT⟩ := units_off_finite (x := fun _ : Unit => y) (fun _ => hy)
    have eq := height_on (T := S ∪ T) (x := y) (fun w hw => hT w
      (fun h => hw (Finset.mem_union_right _ h)) ())
    rw [eq,localSum]
    have hn (w : InfinitePlace K) : 0 ≤ (w.mult:ℝ) * Real.posLog (w.val y) :=
      mul_nonneg (by positivity) Real.posLog_nonneg
    have hf (w : FinitePlace K) : 0 ≤ Real.posLog (w.val y) := Real.posLog_nonneg
    cases v with
    | inl w =>
      refine le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg fun w _ => hf w)
      exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg w.mult)).trans
        (Finset.single_le_sum (fun w _ => hn w) (Finset.mem_univ w))
    | inr w =>
      refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun w _ => hn w) ?_
      rw [weight,Sum.elim_inr,one_mul]
      exact (le_max_right _ _).trans (Finset.single_le_sum (fun w _ => hf w)
        (Finset.mem_union_left T w.property))
  unfold localLog
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ K))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply abs_le.mpr
  refine ⟨?_,hu x hx⟩
  have h := hu _ (inv_ne_zero hx)
  rw [map_inv₀,Real.log_inv,logHeight₁_inv,mul_neg] at h
  exact neg_le.mp h

theorem outside_scaled [Nonempty ι] [Nonempty J] (S : Finset (FinitePlace K))
    {x : ι → K} {a : J → K} (hx : ∀ i, x i ≠ 0) (ha : ∀ j, a j ≠ 0) (f : J → ι) :
    0 ≤ outsidePlus S (fun j => a j * x (f j)) ∧
    outsidePlus S (fun j => a j * x (f j)) ≤ outsidePlus S x + ∑ j, logHeight₁ (a j) := by
  classical
  obtain ⟨T₁,h₁⟩ := units_off_finite hx
  obtain ⟨T₂,h₂⟩ := units_off_finite ha
  let T := S ∪ T₁ ∪ T₂
  have hs : S ⊆ T := Finset.subset_union_left.trans Finset.subset_union_left
  have hX (v : FinitePlace K) (hv : v ∉ T) := h₁ v
    (fun h => hv (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
  have hA (v : FinitePlace K) (hv : v ∉ T) := h₂ v (fun h => hv (Finset.mem_union_right _ h))
  let y := fun j => a j * x (f j)
  have hY (v : FinitePlace K) (hv : v ∉ T) (j : J) : v.val (y j) = 1 := by
    simp only [y,map_mul,hX v hv,hA v hv,one_mul]
  rw [outside_on hs hY,outside_on hs hX]
  refine ⟨Finset.sum_nonneg fun _ _ => Real.posLog_nonneg,?_⟩
  have h (v : AbsoluteValue K ℝ) : Real.posLog (supNorm v y) ≤
      Real.posLog (supNorm v x) + ∑ j, Real.posLog (v (a j)) := by
    obtain ⟨j,e⟩ := norm_attained v y
    rw [← e]
    unfold y
    rw [map_mul,mul_comm]
    refine Real.posLog_mul.trans (add_le_add ?_
      (Finset.single_le_sum (f := fun i => Real.posLog (v (a i))) (fun _ _ => Real.posLog_nonneg) (Finset.mem_univ j)))
    exact Real.posLog_le_posLog (neg_one_lt_zero.le.trans (v.nonneg _))
      (Finite.le_ciSup (fun i => v (x i)) (f j))
  refine (Finset.sum_le_sum (s := T \ S) (fun v _ => h v.val)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_comm (s := T \ S) (t := Finset.univ)]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro j _
  rw [height_on (T := T) (fun v hv => hA v hv j),localSum]
  exact le_add_of_nonneg_of_le
    (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) Real.posLog_nonneg)
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Real.posLog_nonneg))

end Heights
theorem localLog_mul {S : Finset (FinitePlace K)} (v : Place S) {a b : K}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    localLog v (a*b) = localLog v a + localLog v b := by
  simp only [localLog,map_mul,Real.log_mul ((absolute v).pos ha).ne' ((absolute v).pos hb).ne',
    mul_add,add_div]

theorem local_small {S : Finset (FinitePlace K)} (v : Place S) {m : ℕ → ℕ}
    {a : ℕ → K} (ha : ∀ᶠ n : ℕ in atTop, a n ≠ 0)
    (hh : Sublinear m (fun n => logHeight₁ (a n))) :
    Sublinear m (fun n => localLog v (a n)) := by
  let d := (Module.finrank ℚ K : ℝ)
  have ht : Tendsto (fun n => logHeight₁ (a n) / (m n:ℝ) / d) atTop (𝓝 0) := by
    simpa using (show Tendsto _ _ _ from hh).div_const d
  have h : ∀ᶠ n : ℕ in atTop, |localLog v (a n) / (m n:ℝ)| ≤
      logHeight₁ (a n) / (m n:ℝ) / d := by
    filter_upwards [ha] with n hn
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (m n)),div_right_comm _ _ d]
    exact div_le_div_of_nonneg_right (abs_local_le v hn) (Nat.cast_nonneg _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using ht.neg) ht ?_ ?_
  · exact h.mono fun n hn => (abs_le.mp hn).1
  · exact h.mono fun n hn => (abs_le.mp hn).2

theorem scaled_bounds [Nonempty ι] [Nonempty J]
    {S : Finset (FinitePlace K)} {m : ℕ → ℕ}
    {x : ℕ → ι → K} {a : ℕ → J → K} {y : ℕ → J → K} (f : J → ι)
    (hx : ∀ᶠ n : ℕ in atTop, ∀ i, x n i ≠ 0)
    (ha : ∀ᶠ n : ℕ in atTop, ∀ j, a n j ≠ 0)
    (hy : ∀ᶠ n : ℕ in atTop, ∀ j, y n j = a n j * x n (f j))
    (hout : Sublinear m (fun n => outsidePlus S (x n)))
    (hsmall : ∀ j, Sublinear m (fun n => logHeight₁ (a n j)))
    {C : ℝ} (hC : 0 < C)
    (hh : ∀ᶠ n : ℕ in atTop, ∀ i, logHeight₁ (x n i) / (m n:ℝ) ≤ C) :
    Sublinear m (fun n => outsidePlus S (y n)) ∧
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, logHeight (y n) / (m n:ℝ) ≤ B := by
  have ht : Sublinear m (fun n => ∑ j, logHeight₁ (a n j)) := by
    unfold Sublinear at *
    simpa [Finset.sum_div] using tendsto_finsetSum Finset.univ (fun j _ => hsmall j)
  constructor
  · have h : ∀ᶠ n : ℕ in atTop, 0 ≤ outsidePlus S (y n) ∧
        outsidePlus S (y n) ≤ outsidePlus S (x n) + ∑ j, logHeight₁ (a n j) := by
      filter_upwards [hx,ha,hy] with n hx ha hy
      rw [funext hy]
      exact outside_scaled S hx ha f
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hout.add ht)
    · exact h.mono fun n hn => div_nonneg hn.1 (Nat.cast_nonneg _)
    · exact h.mono fun n hn => div_le_div_of_nonneg_right hn.2 (Nat.cast_nonneg _)
  · refine ⟨1+(Fintype.card J:ℝ)*C,by positivity,?_⟩
    filter_upwards [hx,ha,hy,hh,ht.eventually (gt_mem_nhds zero_lt_one)] with n hx ha hy hh he
    have hne (j) : y n j ≠ 0 := hy j ▸ mul_ne_zero (ha j) (hx (f j))
    have hle (j) : logHeight₁ (y n j) ≤ logHeight₁ (a n j) + logHeight₁ (x n (f j)) := by
      rw [hy j]
      exact logHeight₁_mul_le _ _
    refine (div_le_div_of_nonneg_right ((height_le_sum hne).trans
      (Finset.sum_le_sum (fun i _ => hle i))) (Nat.cast_nonneg (m n))).trans ?_
    rw [Finset.sum_add_distrib,add_div]
    refine add_le_add (le_of_lt he) ?_
    rw [Finset.sum_div]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hh (f j))

section Final
variable {E V : Type} [Field E] [AddCommGroup V] [Module K V] [Module E V]
    [Algebra K E] [IsScalarTower K E V]

omit [Algebra K E] [IsScalarTower K E V] in
theorem multiplier_small {S : Finset (FinitePlace K)} {m : ℕ → ℕ}
    (ev : ℕ → Dual K V) (p : E → ℕ → K)
    (hev : ∀ w, w ≠ 0 → ∀ᶠ n : ℕ in atTop, ev n w ≠ 0)
    (hmul : ∀ a w, ∀ᶠ n : ℕ in atTop, ev n (a • w) = p a n * ev n w)
    (hsmall : ∀ a, Sublinear m (fun n => logHeight₁ (p a n)))
    (v : Place S) (a : E) (w : V) (ha : a ≠ 0) (hw : w ≠ 0) :
    Tendsto (fun n => observed ev m v (a • w) n - observed ev m v w n) atTop (𝓝 0) := by
  have hp : ∀ᶠ n : ℕ in atTop, p a n ≠ 0 := by
    filter_upwards [hev _ (smul_ne_zero ha hw),hmul a w] with n hn he
    exact left_ne_zero_of_mul (he ▸ hn)
  apply (show Tendsto _ _ _ from local_small v hp (hsmall a)).congr'
  filter_upwards [hp,hev _ hw,hmul a w] with n hp hw he
  simp [observed,he,localLog_mul v hp hw,add_div]

omit [Algebra K E] [IsScalarTower K E V] in
theorem scalar_case [Nonempty ι] [Subsingleton ι] (S : Finset (FinitePlace K))
    (m : ℕ → ℕ) (b : Basis ι E V) (ev : ℕ → Dual K V)
    (hev : ∀ w, w ≠ 0 → ∀ᶠ n : ℕ in atTop, ev n w ≠ 0)
    (hsmall : ∀ (v : Place S) (a : E) (w : V), a ≠ 0 → w ≠ 0 →
      Tendsto (fun n => observed ev m v (a • w) n - observed ev m v w n) atTop (𝓝 0))
    (hout : Sublinear m (fun n => outsidePlus S (fun i => ev n (b i)))) :
    MovingLower E (observed (S := S) ev m) ι := by
  classical
  let j := Classical.arbitrary ι
  let x := fun n => ev n (b j)
  have h : Sublinear m (fun n => outsidePlus S (fun _ : Unit => x n)) := by
    have e (n : ℕ) (v : AbsoluteValue K ℝ) :
        supNorm v (fun i => ev n (b i)) = supNorm v (fun _ : Unit => x n) := by
      obtain ⟨k,hk⟩ := norm_attained v (fun i => ev n (b i))
      rw [← hk, Subsingleton.elim k j]
      simp [supNorm,x]
    simpa only [outsidePlus,e] using hout
  intro r hr ε hε
  have hdiff (v : Place S) :
      Tendsto (fun n => observed ev m v (r v j) n - observed ev m v (b j) n) atTop (𝓝 0) := by
    let a := b.repr (r v j) j
    have he : a • b j = r v j := by
      have hu : (Finset.univ : Finset ι) = {j} := by ext i; simp [Subsingleton.elim i j]
      simpa only [hu,Finset.sum_singleton] using b.sum_repr (r v j)
    have ha : a ≠ 0 := by
      intro h0
      rw [h0,zero_smul] at he
      exact (hr v).ne_zero j he.symm
    simpa only [he] using hsmall v a (b j) ha (b.ne_zero _)
  have hh : Tendsto (fun n => ∑ v, (observed ev m v (r v j) n - observed ev m v (b j) n))
      atTop (𝓝 0) := by simpa using tendsto_finsetSum Finset.univ (fun v _ => hdiff v)
  filter_upwards [one_coordinate (x := x) (hev _ (b.ne_zero j)) h (half_pos hε),
    hh.eventually (lt_mem_nhds (neg_neg_of_pos (half_pos hε)))] with n hn he
  change -(ε/2) < ∑ v, (observed ev m v (r v j) n - observed ev m v (b j) n) at he
  rw [Finset.sum_sub_distrib] at he
  change -(ε/2) ≤ ∑ v : Place S, observed ev m v (b j) n at hn
  have hu : (Finset.univ : Finset ι) = {j} := by
    ext i
    simp [Subsingleton.elim i j]
  simp only [hu,Finset.sum_singleton]
  linarith

/-- The only Diophantine input here is the fixed-target theorem.
Evaluation is linear over the constant field. Compatibility with
moving scalars is needed eventually for each fixed pair only. -/
theorem moving_bases [Nonempty ι] (st : FixedST K) (S : Finset (FinitePlace K))
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (b : Basis ι E V) (ev : ℕ → Dual K V) (p : E → ℕ → K)
    (hev : ∀ w, w ≠ 0 → ∀ᶠ n : ℕ in atTop, ev n w ≠ 0)
    (hmul : ∀ a w, ∀ᶠ n : ℕ in atTop, ev n (a • w) = p a n * ev n w)
    (hsmall : ∀ a, Sublinear m (fun n => logHeight₁ (p a n)))
    (hout : Sublinear m (fun n => outsidePlus S (fun i => ev n (b i))))
    {C : ℝ} (hC : 0 < C)
    (hh : ∀ᶠ n : ℕ in atTop, ∀ i, logHeight₁ (ev n (b i)) / (m n:ℝ) ≤ C) :
    MovingLower E (observed (S := S) ev m) ι := by
  have hlocal := multiplier_small (S := S) ev p hev hmul hsmall
  cases subsingleton_or_nontrivial ι with
  | inl h => exact scalar_case S m b ev hev hlocal hout
  | inr h =>
    have hb : ∃ D : ℝ, 0 < D ∧ ∀ (v : Place S) i, ∀ᶠ n : ℕ in atTop,
        observed ev m v (b i) n ≤ D := by
      have hd : (0:ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
      refine ⟨C / (Module.finrank ℚ K:ℝ),div_pos hC hd,fun v i => ?_⟩
      filter_upwards [hev _ (b.ne_zero i),hh] with n hn he
      unfold observed
      refine (div_le_div_of_nonneg_right
        ((le_abs_self _).trans (abs_local_le v hn)) (Nat.cast_nonneg _)).trans ?_
      rw [div_right_comm]
      exact div_le_div_of_nonneg_right (he i) hd.le
    apply moving_lower st hm
    intro rows hrows
    refine expansions_of_bounds S m b ev hev hlocal hb ?_ rows hrows
    intro J _ _ f a ha
    have hy : ∀ᶠ n : ℕ in atTop, ∀ j,
        ev n (a j • b (f j)) = p (a j) n * ev n (b (f j)) :=
      eventually_all.mpr fun j => hmul _ _
    have hx := eventually_all.mpr (fun i => hev _ (b.ne_zero i))
    have hp : ∀ᶠ n : ℕ in atTop, ∀ j, p (a j) n ≠ 0 := by
      filter_upwards [hy,eventually_all.mpr
        (fun j => hev _ (smul_ne_zero (ha j) (b.ne_zero (f j))))] with n hn he
      exact fun j => left_ne_zero_of_mul ((hn j) ▸ he j)
    exact scaled_bounds (x := fun n i => ev n (b i)) (a := fun n j => p (a j) n)
      f hx hp hy hout (fun j => hsmall (a j)) hC hh

/-- A domain at time n need only contain each fixed vector eventually.
Values outside the domain are irrelevant. -/
def PartialLinear (K : Type) [Field K] [Module K V] (ev : ℕ → V → K) : Prop :=
  ∃ (U : ℕ → Submodule K V) (f : ∀ n, Dual K (U n)),
    (∀ n (w : U n), f n w = ev n w) ∧ ∀ w : V, ∀ᶠ n : ℕ in atTop, w ∈ U n

omit [NumberField K] [Module E V] [Algebra K E] [IsScalarTower K E V] in
theorem partial_extension {ev : ℕ → V → K} (h : PartialLinear K ev) :
    ∃ g : ℕ → Dual K V, ∀ w, ∀ᶠ n : ℕ in atTop, g n w = ev n w := by
  obtain ⟨U,f,he,hu⟩ := h
  choose g hg using fun n => (f n).exists_extend
  refine ⟨g,fun w => ?_⟩
  filter_upwards [hu w] with n hn
  exact (DFunLike.congr_fun (hg n) ⟨w,hn⟩).trans (he n ⟨w,hn⟩)

theorem moving_partial [Nonempty ι] (st : FixedST K) (S : Finset (FinitePlace K))
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (b : Basis ι E V) (ev : ℕ → V → K) (p : E → ℕ → K)
    (hdom : PartialLinear K ev)
    (hev : ∀ w, w ≠ 0 → ∀ᶠ n : ℕ in atTop, ev n w ≠ 0)
    (hmul : ∀ a w, ∀ᶠ n : ℕ in atTop, ev n (a • w) = p a n * ev n w)
    (hsmall : ∀ a, Sublinear m (fun n => logHeight₁ (p a n)))
    (hout : Sublinear m (fun n => outsidePlus S (fun i => ev n (b i))))
    {C : ℝ} (hC : 0 < C)
    (hh : ∀ᶠ n : ℕ in atTop, ∀ i, logHeight₁ (ev n (b i)) / (m n:ℝ) ≤ C) :
    MovingLower E (fun (v : Place S) w n => localLog v (ev n w) / (m n:ℝ)) ι := by
  obtain ⟨g,hg⟩ := partial_extension hdom
  have hb : ∀ᶠ n : ℕ in atTop, ∀ i, g n (b i) = ev n (b i) :=
    eventually_all.mpr fun i => hg _
  have hp : ∀ w, w ≠ 0 → ∀ᶠ n : ℕ in atTop, g n w ≠ 0 := by
    intro w hw
    filter_upwards [hg w,hev w hw] with n he hn
    exact he ▸ hn
  have hg' (a : E) (w : V) : ∀ᶠ n : ℕ in atTop, g n (a • w) = p a n * g n w := by
    filter_upwards [hg (a • w),hg w,hmul a w] with n h₁ h₂ h₃
    rw [h₁,h₂,h₃]
  have h₁ : Sublinear m (fun n => outsidePlus S (fun i => g n (b i))) := by
    apply (show Tendsto _ _ _ from hout).congr'
    filter_upwards [hb] with n hn
    simp only [hn]
  have h₂ : ∀ᶠ n : ℕ in atTop, ∀ i, logHeight₁ (g n (b i)) / (m n:ℝ) ≤ C := by
    filter_upwards [hb,hh] with n hn he i
    rw [hn]; exact he i
  intro rows hi ε hε
  filter_upwards [moving_bases st S hm b g p hp hg' hsmall h₁ hC h₂ rows hi ε hε,
    eventually_all.mpr (fun v => eventually_all.mpr (fun i => hg (rows v i)))] with n h e
  simpa only [observed,e] using h

/-- The moving bound supplies the lower estimate in the one-row exchange. -/
theorem moving_exchange [Nonempty ι] (st : FixedST K) (S : Finset (FinitePlace K))
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (b : Basis ι E V) (ev : ℕ → V → K) (p : E → ℕ → K)
    (hdom : PartialLinear K ev)
    (hev : ∀ w, w ≠ 0 → ∀ᶠ n : ℕ in atTop, ev n w ≠ 0)
    (hmul : ∀ a w, ∀ᶠ n : ℕ in atTop, ev n (a • w) = p a n * ev n w)
    (hsmall : ∀ a, Sublinear m (fun n => logHeight₁ (p a n)))
    (hout : Sublinear m (fun n => outsidePlus S (fun i => ev n (b i))))
    {C : ℝ} (hC : 0 < C)
    (hh : ∀ᶠ n : ℕ in atTop, ∀ i, logHeight₁ (ev n (b i)) / (m n:ℝ) ≤ C)
    (B : Place S → Basis ι E V) (r : Place S → V)
    (w : Place S → ι → ℝ) (w₀ : Place S → ℝ)
    (hupper : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ v i,
      localLog v (ev n (B v i)) / (m n:ℝ) ≤ w v i + ε ∧
      localLog v (ev n (r v)) / (m n:ℝ) ≤ w₀ v + ε)
    (hprod : ∀ i, ∑ v, w v i = 0)
    (v : Place S) (i : ι) (hpivot : (B v).repr (r v) i ≠ 0) :
    w v i ≤ w₀ v := by
  classical
  exact exchange_weight B r _ w w₀
    (moving_partial st S hm b ev p hdom hev hmul hsmall hout hC hh) hupper hprod v i hpivot

end Final
end RPH.Moving
