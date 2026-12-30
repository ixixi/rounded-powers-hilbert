module

public import RPH.ModelHeightFinite
public import RPH.ModelHeightRatioEval

@[expose] public section


/-! At any chosen place, two metric frames and the coefficient of the
translated logarithmic equation are controlled on a common neighbourhood. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.ModelHeight RPH.ModelHeight.Fibre RPH.Projection RPH.Laurent RPH.LogForm
open RPH.DivisorOrder RPH.Series
open scoped Classical
namespace RPH.ModelHeight.Cover
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper Family.ft
variable {K E Ω α : Type} [Field K] [NumberField K] [Field E] [Field Ω] [Fintype α]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    [Algebra K E] [Algebra E Ω] [Algebra K Ω]
    {M : Arithmetic V.π} {F : Family (V.i ≫ M.j) V.ι}
    (L : ∀ y, LocalData V y) (σ : V.X.functionField ≃+* Ω)

attribute [local instance] PoleChart.inhabited

variable {n : ℕ} {e : E} (D : V.Correction M F n e) (m : ℕ)

variable {L σ D m} (A : CorrectedChart L σ D m)
local notation "valOf" => OAI.NumberTheory.Vojta.value

variable {H B : V.X.Modules} (d : Metric V.π H) (b : Metric V.π B)
    (R : RationalFrame (V := V) (H := H)) (S : RationalFrame (V := V) (H := B))

open Filter RPH.ModelHeight.Bounded RPH.Moving RPH.Box

omit [Algebra K E] [Algebra E Ω] [Algebra K Ω] in
theorem regular_bound (x : ℕ → Pt V.π K) (v : AbsoluteValue K ℝ)
    (y : V.X) (h : Around v (fun n => (x n).val) y)
    (U : V.X.Opens) (hy : y ∈ U) (u : Γ(V.X,U)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atInfinity, ∃ h : supp (x n).val ∈ U,
      v (scalar (evalAt (x n).val) U h u) ≤ C := by
  obtain ⟨W,hW,hw,hU⟩ := exists_isAffineOpen_mem_and_subset (X := V.X) (U := U) (x := y) hy
  let i := hW.fromSpec
  have hi (z) : i z ∈ U := hU (hW.range_fromSpec.le (Set.mem_range_self z))
  obtain ⟨g,hg,hb⟩ := h _ i (hW.range_fromSpec.ge hw)
  let r := restrictToAffine i hi u
  obtain ⟨c,hc⟩ := (limited_coe v (fun n => g n r)).mp (hb r)
  refine ⟨max c 1,lt_max_of_lt_right one_pos,?_⟩
  filter_upwards [hg,hc] with n hn hcn
  rw [← hn]
  refine ⟨hi _,?_⟩
  have h₁ : scalar (evalAt (spMap (g n) ≫ i)) U (hi _) u = g n r :=
    restrictToAffine_eval i hi _ _
  rw [h₁]
  exact le_max_of_le_left hcn

omit [Algebra K E] [Algebra E Ω] [Algebra K Ω] in
theorem control (setup : Setup) (hH : IsLine H) (hB : IsLine B)
    (T : Finset (FinitePlace K)) (v : Moving.Place T) (g : ℕ → V.R →ₐ[K] K) :
    let x := fun n => chartPoint V.i V.hi (g n)
    ∃ y : V.X, Around (absolute v) (fun n => (x n).val) y ∧
      FrameControl d x y T v ∧ FrameControl b x y T v := by
  intro x
  cases v with
  | inr w => exact finite_control d x T b setup hH hB w
  | inl w =>
    obtain ⟨y,hy⟩ := center w.val V.π V.i V.hi g
    exact ⟨y,hy,arch_control d x y T setup hH w hy,arch_control b x y T setup hB w hy⟩

set_option maxHeartbeats 850000 in
theorem local_bound (setup : Setup) (hH : IsLine H) (hB : IsLine B)
    (hσ : Compatible V σ) (hc : ∀ y, (L y).embed = fromStalk σ y)
    (h : RealizesJ d b R S L)
    (T : Finset (FinitePlace K)) (v : Moving.Place T) (g : ℕ → V.R →ₐ[K] K) :
    let x := fun n => chartPoint V.i V.hi (g n)
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atInfinity,
      ∀ (hr : supp (x n).val ∈ R.U) (hs : supp (x n).val ∈ S.U),
        d.normAt (x n) (R.value d (x n) hr) T v * b.normAt (x n) (S.value b (x n) hs) T v ≤
          C * ∏ i : Fin l, max 1 (absolute v
            (g n (translated f P V.u V.tor (chartIndex f T v) i))) := by
  intro x
  obtain ⟨y,hy,⟨U,hu,c,hc',hd⟩,⟨W,hw,k,hk,hb⟩⟩ := control d b setup hH hB T v g
  let w := chartIndex f T v
  obtain ⟨A,ha,hA,z,I,he⟩ := RealizesJ.factor d b R S h hc y U W hu hw w
  obtain ⟨m,hm,hz⟩ := regular_bound x (absolute v) y hy A ha z
  refine ⟨c*k*m,by positivity,?_⟩
  filter_upwards [hd,hb,hz] with n h₁ h₂ h₃
  obtain ⟨h₁,H₁⟩ := h₁
  obtain ⟨h₂,H₂⟩ := h₂
  obtain ⟨h₃,H₃⟩ := h₃
  intro hr hs
  have hr' := R.nonzero d setup (x n) hr
  have hs' := S.nonzero b setup (x n) hs
  have h' := scalar_factor d b R S hσ setup U W A z _ he (g n) hr hs h₁ h₂ h₃
  have H := mul_le_mul (H₁ _ hr') (H₂ _ hs')
    (b.normAt_pos _ _ _ hs' v).le (mul_nonneg hc'.le ((absolute v).nonneg _))
  rw [mul_mul_mul_comm,← map_mul,h',map_mul,map_prod (g n)] at H
  refine H.trans ?_
  rw [mul_assoc (c*k)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul H₃
    (max_product (u := fun i => g n (translated f P V.u V.tor w i)) (absolute v) I)
    ((absolute v).nonneg _) hm.le) (mul_pos hc' hk).le

end RPH.ModelHeight.Cover
