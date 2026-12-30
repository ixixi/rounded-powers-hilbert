module

public import RPH.MovingTotalBases
public import RPH.FixedSpecialization

@[expose] public section


/-! The numerical liminf for moving bases. The upper bound for the
individual rows ensures that this is an ordinary real liminf. -/
noncomputable section
open Filter Module NumberField Height
open scoped Topology
namespace RPH.Moving.Total
variable {K ι : Type} [Field K] [NumberField K] [Fintype ι]
variable {E V : Type} [Field E] [AddCommGroup V] [Module K V] [Module E V]
    [Algebra K E] [IsScalarTower K E V]

omit [NumberField K] [Algebra K E] [IsScalarTower K E V] in
theorem evaluate_row (b : Basis ι E V) (ev : ℕ → V → K) (p : E → ℕ → K)
    (hdom : PartialLinear K ev)
    (hmul : ∀ a w, ∀ᶠ n : ℕ in atTop, ev n (a • w) = p a n * ev n w) (w : V) :
    ∀ᶠ n : ℕ in atTop, ev n w = ∑ i, p (b.repr w i) n * ev n (b i) := by
  obtain ⟨g,hg⟩ := partial_extension hdom
  filter_upwards [hg w,eventually_all.mpr (fun i => hg (b.repr w i • b i)),
    eventually_all.mpr (fun i => hmul (b.repr w i) (b i))] with n h₁ h₂ h₃
  rw [← h₁]
  have h := congrArg (g n) (b.sum_repr w).symm
  simpa only [map_sum,h₂,h₃] using h

omit [Algebra K E] [IsScalarTower K E V] in
theorem row_height {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (b : Basis ι E V) (ev : ℕ → V → K) (p : E → ℕ → K)
    (hdom : PartialLinear K ev)
    (hmul : ∀ a w, ∀ᶠ n : ℕ in atTop, ev n (a • w) = p a n * ev n w)
    (hsmall : ∀ a, Sublinear m (fun n => logHeight₁ (p a n))) {C : ℝ}
    (hh : ∀ᶠ n : ℕ in atTop, ∀ i, logHeight₁ (ev n (b i)) / (m n:ℝ) ≤ C) (w : V) :
    ∀ᶠ n : ℕ in atTop, logHeight₁ (ev n w) / (m n:ℝ) ≤ 1 + ∑ _ : ι, (1+C) := by
  let D := (totalWeight K:ℝ) * Real.log (Finset.univ : Finset ι).card
  have hc := (tendsto_const_nhds (x := D)).div_atTop
    (tendsto_natCast_atTop_atTop.comp hm)
  have hp (i : ι) := (show Tendsto _ _ _ from hsmall (b.repr w i)).eventually_lt_const
    zero_lt_one
  filter_upwards [evaluate_row b ev p hdom hmul w,hh,hc.eventually_lt_const zero_lt_one,
    eventually_all.mpr hp] with n he h₁ h₂ h₃
  rw [he]
  apply (div_le_div_of_nonneg_right (logHeight₁_sum_le _ _) (Nat.cast_nonneg _)).trans
  rw [add_div,Finset.sum_div]
  refine add_le_add h₂.le (Finset.sum_le_sum fun i _ => ?_)
  apply (div_le_div_of_nonneg_right (logHeight₁_mul_le _ _) (Nat.cast_nonneg _)).trans
  rw [add_div]
  exact add_le_add (h₃ i).le (h₁ i)

/-- Total-degree moving bases, with the fixed-form theorem supplied over K. -/
theorem moving_liminf [Nonempty ι] (S : Finset (FinitePlace K))
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (b : Basis ι E V) (ev : ℕ → V → K) (p : E → ℕ → K)
    (hdom : PartialLinear K ev)
    (hev : ∀ w, w ≠ 0 → ∀ᶠ n : ℕ in atTop, ev n w ≠ 0)
    (hmul : ∀ a w, ∀ᶠ n : ℕ in atTop, ev n (a • w) = p a n * ev n w)
    (hsmall : ∀ a, Sublinear m (fun n => logHeight₁ (p a n)))
    (hout : Sublinear m (fun n => outsidePlus S (fun i => ev n (b i))))
    {C : ℝ} (hC : 0 < C)
    (hh : ∀ᶠ n : ℕ in atTop, ∀ i, logHeight₁ (ev n (b i)) / (m n:ℝ) ≤ C)
    (rows : Place S → ι → V) (hi : ∀ v, LinearIndependent E (rows v)) :
    0 ≤ liminf (fun n => (∑ v, ∑ i, localLog v (ev n (rows v i))) / (m n:ℝ)) atTop := by
  simp only [Finset.sum_div]
  let D := (1 + ∑ _ : ι, (1+C)) / (Module.finrank ℚ K:ℝ)
  have hu (v : Place S) (i : ι) :
      ∀ᶠ n : ℕ in atTop, localLog v (ev n (rows v i)) / (m n:ℝ) ≤ D := by
    filter_upwards [hev _ ((hi v).ne_zero i),
      row_height hm b ev p hdom hmul hsmall hh (rows v i)] with n hx hn
    apply (div_le_div_of_nonneg_right
      ((le_abs_self _).trans (abs_local_le v hx)) (Nat.cast_nonneg _)).trans
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right hn (Nat.cast_nonneg _)
  have hub : ∀ᶠ n : ℕ in atTop,
      (∑ v, ∑ i, localLog v (ev n (rows v i)) / (m n:ℝ)) ≤ ∑ _ : Place S, ∑ _ : ι, D := by
    filter_upwards [eventually_all.mpr (fun v => eventually_all.mpr (hu v))] with n hn
    exact Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun i _ => hn v i
  have h := moving_partial (Specialization.fixed K) S hm b ev p hdom hev hmul hsmall hout hC hh
  apply le_of_forall_lt_imp_le_of_dense
  intro a ha
  exact le_liminf_of_le (isBoundedUnder_of_eventually_le hub).isCoboundedUnder_ge
    (by simpa only [neg_neg] using h rows hi (-a) (neg_pos.mpr ha))

open RPH.Parameters RPH.GenericGerms

omit [NumberField K] in
/-- Coefficients and point coordinates can be represented simultaneously
by linear evaluations without evaluating the field at any individual time. -/
theorem realize_rows (φ : E →+* Sequences K)
    (hφ : ∀ c : K, φ (algebraMap K E c) = emit K (fun _ => c))
    (p : E → ℕ → K) (hp : ∀ a, emit K (p a) = φ a) (x : ℕ → ι → K) :
    ∃ ev : ℕ → (ι → E) → K, PartialLinear K ev ∧
      (∀ a w, ∀ᶠ n : ℕ in atTop, ev n (a • w) = p a n * ev n w) ∧
      (∀ᶠ n : ℕ in atTop, ∀ i, ev n (Pi.basisFun E ι i) = x n i) ∧
      ∀ w : ι → E, ∀ᶠ n : ℕ in atTop, ev n w = ∑ i, p (w i) n * x n i := by
  let := φ.toAlgebra
  let := tower φ hφ
  let b := Pi.basisFun E ι
  let z (i : ι) := emit K (fun n => x n i)
  let f : (ι → E) →ₗ[E] Sequences K := b.constr E z
  obtain ⟨G,hG⟩ := lift_exists K
  let ev (n : ℕ) : Dual K (ι → E) := (LinearMap.proj n).comp (G.comp (f.restrictScalars K))
  have hdom : PartialLinear K (fun n w => ev n w) := by
    refine ⟨fun _ => ⊤,fun n => (⊤ : Submodule K (ι → E)).dualRestrict (ev n),
      fun _ _ => rfl,fun _ => Eventually.of_forall fun _ => Submodule.mem_top⟩
  have hmul (a : E) (w : ι → E) : ∀ᶠ n : ℕ in atTop, ev n (a • w) = p a n * ev n w := by
    have he : emit K (G (f (a • w))) = emit K (p a * G (f w)) := by
      rw [map_mul,hG,hG,hp,map_smul,Algebra.smul_def]; rfl
    exact emit_eq.mp he
  have hb : ∀ᶠ n : ℕ in atTop, ∀ i, ev n (b i) = x n i := by
    apply eventually_all.mpr
    intro i
    have he : emit K (G (f (b i))) = z i := (hG _).trans (b.constr_basis E z i)
    exact emit_eq.mp he
  refine ⟨fun n w => ev n w,hdom,hmul,hb,fun w => ?_⟩
  filter_upwards [evaluate_row b _ p hdom hmul w,hb] with n he h
  simpa only [h,b,Pi.basisFun_repr] using he

/-- The matrix formulation for arbitrary representatives of the coefficient
germs. The dimension can be one. No exceptional-set data are assumed. -/
theorem matrix_liminf [Nonempty ι] [DecidableEq ι] (S : Finset (FinitePlace K))
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (φ : E →+* Sequences K) (hφ : ∀ c : K, φ (algebraMap K E c) = emit K (fun _ => c))
    (p : E → ℕ → K) (hp : ∀ a, emit K (p a) = φ a)
    (hsmall : ∀ a, Sublinear m (fun n => logHeight₁ (p a n)))
    (x : ℕ → ι → K) (hout : Sublinear m (fun n => outsidePlus S (x n)))
    {C : ℝ} (hC : 0 < C) (hh : ∀ᶠ n : ℕ in atTop, ∀ i, logHeight₁ (x n i) / (m n:ℝ) ≤ C)
    (hx : ∀ w : ι → E, w ≠ 0 → ∀ᶠ n : ℕ in atTop, (∑ j, p (w j) n * x n j) ≠ 0)
    (A : Place S → Matrix ι ι E) (hA : ∀ v, IsUnit (A v)) :
    0 ≤ liminf (fun n => (∑ v, ∑ i, localLog v (∑ j, p (A v i j) n * x n j)) /
      (m n:ℝ)) atTop := by
  obtain ⟨ev,hdom,hmul,hb,he⟩ := realize_rows φ hφ p hp x
  have hn (w : ι → E) (hw : w ≠ 0) : ∀ᶠ n : ℕ in atTop, ev n w ≠ 0 := by
    filter_upwards [hx w hw,he w] with n h h'
    rwa [h']
  have ho : Sublinear m (fun n => outsidePlus S (fun i => ev n (Pi.basisFun E ι i))) := by
    apply (show Tendsto _ _ _ from hout).congr'
    filter_upwards [hb] with n h
    simp only [h]
  have hu : ∀ᶠ n : ℕ in atTop, ∀ i, logHeight₁ (ev n (Pi.basisFun E ι i)) / (m n:ℝ) ≤ C := by
    filter_upwards [hb,hh] with n h h' i
    rw [h]
    exact h' i
  have hl := moving_liminf S hm (Pi.basisFun E ι) ev p hdom hn hmul hsmall ho hC hu
    (fun v => (A v).row) (fun v => Matrix.linearIndependent_rows_of_isUnit (hA v))
  apply hl.trans_eq
  apply liminf_congr
  filter_upwards [eventually_all.mpr (fun v => eventually_all.mpr
    (fun i => he ((A v).row i)))] with n h
  simp only [h]
  rfl

end RPH.Moving.Total
