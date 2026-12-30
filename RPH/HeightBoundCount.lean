module

public import RPH.HeightBound

@[expose] public section


/-! Apply the three-height estimate to the truncated inequality,
retaining the same specialization in the pole estimate. -/
noncomputable section
open Filter CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.Box RPH.Moving RPH.Projection RPH.GenericBounds RPH.GenericGerms RPH.Parameters
open RPH.GenericIndependence
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
section
variable {K E : Type} [Field K] [NumberField K] [Field E]
    {X : Scheme.{0}} {π : X ⟶ sp K} {L B A H : X.Modules}
    (d : Metric π L) (b : Metric π B) (e : Metric π A) (a₀ : Metric π H)
    (x : ℕ → Pt π K) (S : Finset (FinitePlace K))
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} (f : LocalFrame a K) (P : Split (f.W c) p l)
    (z : ℕ → Fin k → ℤ) (m : ℕ → ℕ) (r s t : ℕ → K) (u : ℕ → K)

variable [AlgebraicGeometry.IsIntegral X] [IsProper π] (setup : Setup)
    (hl : IsLine L) (hb : IsLine B) (ha : IsLine A)
    (hm : StrictMono m)
    (he : Sublinear (fun n => f.M*m n+c)
      (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c))))
    {φ : E →+* Sequences K}
    (hs : SmallMap m φ)
    (h₀ : Generators b x S φ) (h₁ : Generators e x S φ)
    (hlin : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, a₀.total x n ≤ C * m n)
    (hv : ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, ∀ᶠ n in atTop,
      d.height (x n) ≤ ε * a₀.height (x n) + D)
    {C : ℕ} {M N : Moving.Place S → ℝ}
    (hM : ∀ w, 0 < M w)
    (h : ∀ᶠ n in atTop, AtPoints d b e x S f P z m r s t u C M N n)

include setup hl hb ha hm he hs h₀ h₁ hlin hv hM h in
set_option maxHeartbeats 600000 in
theorem conclusion_of_height_bound :
    Sublinear m (fun n => away S (d.finite (x n) (r n) + b.finite (x n) (s n))) ∧
    Low S m (emit K u) := by
  obtain ⟨B₀,hB₀,hB'⟩ := base_bound b x S setup hb hm hs h₀
  obtain ⟨B₁,hB₁,hA'⟩ := base_bound e x S setup ha hm hs h₁
  let J (n) := away S (d.finite (x n) (r n) + b.finite (x n) (s n))
  let A₁ (n) := away S (e.finite (x n) (t n))
  have hc : ∀ᶠ n in atTop, 0 ≤ J n ∧ fee S (u n) ≤ C * J n + A₁ n := by
    filter_upwards [h] with n hn
    obtain ⟨hr,hs',ht,hu,_⟩ := hn
    exact local_cost d b e _ _ _ _ S setup hl hb ha hr hs' ht hu
  have hJ : Sublinear m J := by
    refine outside_sublinear hm J
      (fun n => d.included (x n) (r n) S + b.included (x n) (s n) S)
      (d.total x) B₀ (a₀.total x) (hc.mono fun _ h' => h'.1) ?_ hB₀ ?_
      hlin (total_bound d x a₀ hv)
    · filter_upwards [h,hB'] with n hn hn'
      unfold J
      rw [global_cost d b _ _ _ S setup hl hb hn.1 hn.2.1]
      exact add_le_add (le_refl _) hn'
    · have hp := sum_small (f := fun w n =>
          weight w * Real.log (M w) + penalty f P z S m w n)
          (fun w => (sublinear_const hm _).add (penalty_small f P z S hm he w))
      refine ⟨_,hp,?_⟩
      filter_upwards [h] with n hn
      exact effective_lower d b _ _ _ S hn.1 hn.2.1 f P z m n M hM hn.2.2.2.2.1
  refine ⟨hJ,low_of _ ?_⟩
  let W := ∑ w, weight w * Real.log (N w)
  apply pole_sublinear C hJ (hB₁.add (sublinear_const hm W))
    (Eventually.of_forall fun _ => (IntegralCost.fee_le _ _).1)
  filter_upwards [h,hc,hA'] with n hn hn' hn''
  have ha₁ := auxiliary_lower e (x n) (t n) S hn.2.2.1 N hn.2.2.2.2.2
  have ha₂ := e.degree_height (x n) (t n) setup ha hn.2.2.1 S
  refine hn'.2.trans (add_le_add (le_refl _) ?_)
  unfold A₁ W
  unfold Metric.total at hn''
  linarith

end

open CategoryTheory.Limits RPH.GenericLaurent RPH.Laurent RPH.Series RPH.VojtaUse
namespace OverBase
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
attribute [local instance] Base.ring Base.alg Base.ft Base.dom Base.integral Base.op
attribute [local instance] RPH.ProjectiveLine.proper RPH.ProjectiveLine.chart_open

variable {K E Ω I : Type} [Field K] [NumberField K] [Field E] [Field Ω] [Fintype I]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {x : I → E}
    {V : Cover f P ρ η} {B : Base ρ x} (τ : OverBase V B)
    [Algebra (TorusField E f.s l) Ω]
    [IsScalarTower (RingOf E f.s l) (TorusField E f.s l) Ω]
    [FiniteDimensional (TorusField E f.s l) Ω]

local notation "R₀" => RingOf E f.s l
local notation "κ₀" => RingHom.comp (algebraMap R₀ Ω) (algebraMap E R₀)
local notation "T" => ChartTarget.space B.X f.s l
local notation "π₀" => ChartTarget.coord B.X f.s l

set_option maxHeartbeats 2400000 in
/-- The bad places are fixed before the observation sequence. The
projective embedding used for the comparison comes from the chosen base. -/
theorem bounded_specialization (setup : Setup) (theoremA : Truncated) (A : Pencil)
    {n : ℕ} (u : Fin n → E)
    (hu : let _ := ρ.toAlgebra; IsTranscendenceBasis K u)
    (hj : ∀ i, u i ∈ Set.range x)
    (g : V.X ⟶ T) (hb : g ≫ prod.fst = τ.proj)
    (ht : ∀ i, g ≫ π₀ (.inl i) = V.q (.inl (i,true)))
    (hz : ∀ j, V.i ≫ g ≫ π₀ (.inr j) =
      atValue (affineValue V none j) ≫ ProjectiveLine.chart)
    (hpos : 0 < f.s) (h : V.LogSections) :
    ∃ S, Weighted.Admissible f S ∧
      ∀ (m : ℕ → ℕ) (φ : E →+* Sequences K), StrictMono m →
        (∀ r, φ (ρ r) = emit K (fun _ => r)) → SmallMap m φ →
      ∀ z : ℕ → Fin k → ℤ,
        Sublinear (fun n => f.M*m n+c)
          (fun n => logErrorAt a (f.M*m n+c) (z (f.M*m n+c))) →
      ∀ ψ : Ω →+* Sequences K,
        (∀ v : R₀, ψ (algebraMap R₀ Ω v) = observe f φ P z m v) → Low S m (ψ η) := by
  obtain ⟨_,H,hh,a₀,_,_,_,hbig,_,hlifts⟩ := τ.bounded_target_bundle setup A u hu hj g hb ht hz hpos
  obtain ⟨B₀,B₁,hB₀,hB₁,d,b,e,h₀,h₁,S,hS,r,s,t,C,M,N,hM,h⟩ := h
  obtain ⟨J,hJ,q,_⟩ := B.proj
  refine ⟨S,hS,?_⟩
  intro m φ hm hc hs z he ψ hψ
  obtain ⟨b',_,hp⟩ := hlifts m φ hm hc hs
  obtain ⟨y,hy,_,hv,hh'⟩ := hp z he ψ hψ
  obtain ⟨_,_,_,hlin⟩ := hh' J q
  have hg : ∀ᶠ n in atTop, ∀ i, y n (V.u i) = ModelHeight.value f P z m n i :=
    hv.mono fun _ hn => hn.1
  have hn (r : V.R) (hr : r ≠ 0) : ∀ᶠ n in atTop, y n r ≠ 0 := by
    apply unit_nonzero
    rw [hy]
    exact (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ V.inj).mpr hr)).map _
  have ht' : ∀ᶠ n in atTop, ∀ a ∈ f.support, y n (V.tor a) = atT f (m n) a := by
    refine (eventually_all_finite f.support.finite_toSet).mpr fun w hw => emit_eq.mp ?_
    rw [hy,V.ht w hw,hψ,observe,eval_torus]
    rfl
  have hv' := bound setup f P z m V.i V.hi V.u y V.q (fun _ => ProjectiveLine.chart)
    V.hq hg S hS theoremA V.D V.snc V.boundary H hh hbig d a₀ hn
  have log := (setup.variety V.π).log inferInstance
  have hl := (log.canonical V.D (log.snc V.D V.snc)).1
  have hbase (v : E) : ψ (κ₀ v) = φ v := by
    rw [RingHom.comp_apply,hψ,observe,eval_constant]
  have hB := integral_generators V.i V.hi V.ι b κ₀ setup hB₀ h₀ S
  have hE := integral_generators V.i V.hi V.ι e κ₀ setup hB₁ h₁ S
  rw [← V.pole,← hy V.ξ]
  exact (conclusion_of_height_bound d b e a₀ (fun n => chartPoint V.i V.hi (y n)) S f P z m
    (r ∘ y) (s ∘ y) (t ∘ y) (fun n => y n V.ξ) setup hl hB₀ hB₁ hm he hs
    (chart_generators V.i V.hi S V.ι b κ₀ φ ψ hbase y hy hB)
    (chart_generators V.i V.hi S V.ι e κ₀ φ ψ hbase y hy hE)
    hlin hv' hM (chart_sections V.i V.hi S d f P V.u V.tor b e r s t V.ξ C M N h hS y z m hg ht')).2

end OverBase
end RPH.ModelHeight
