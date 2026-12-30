module

public import RPH.MovingTotalExpansion
public import RPH.MovingTotalSlope

@[expose] public section


/-! Moving bases via the total-degree filtration, with eventual scalar
compatibility. The scalar case uses the product formula directly. -/
noncomputable section
open Filter Module NumberField Height
open scoped Topology
namespace RPH.Moving.Total
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
variable {E V : Type} [Field E] [AddCommGroup V] [Module K V] [Module E V]
    [Algebra K E] [IsScalarTower K E V]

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
    obtain ⟨D,hD,hbase⟩ := hb
    intro rows hrows ε hε
    let A := entries b rows
    let s := fun u => Module.finrank K (powers K A u)
    refine lower_of_ratio (s := s) st hm (powers_pos A) (powers_mono A) (powers_subsequence K A)
      (by positivity : 0 < D+1) (expansions_of_bounds S m b ev hev hlocal hbase ?_ rows hrows) hε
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

end RPH.Moving.Total
