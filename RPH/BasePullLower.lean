module

public import RPH.BasePullHeight

@[expose] public section


/-! Uniform lower bounds on the actual metric used for each correction.
An integral section, nonzero throughout the chart, suffices. -/
noncomputable section
open Filter Topology CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta MvPolynomial
open RPH.Projection RPH.GenericLaurent RPH.Laurent RPH.Series RPH.ModelHeight.Fibre RPH.LogForm
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Base.ring Base.alg Base.ft Base.dom Base.integral Base.op Base.proper Base.sm
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral Cover.op Cover.proper Cover.sm Family.ft
variable {K E Ω I : Type} [Field K] [Field E] [Field Ω] {ρ : K →+* E} {x : I → E}
    {B : Base ρ x} {β : B.X.functionField ≃+* E}

variable [NumberField K] {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {η : Ω} {V : Cover f P ρ η}
    {σ : V.X.functionField ≃+* Ω} (τ : OverBase V B)
local notation "κ₀" => RingHom.comp (algebraMap (RingOf E f.s l) Ω)
  (algebraMap E (RingOf E f.s l))

namespace Cover
open Bounded RPH.Moving RPH.Box
variable {H : V.X.Modules} (d : Metric V.π H) (setup : Setup) (hl : IsLine H)
local notation "valOf" => OAI.NumberTheory.Vojta.value

include setup hl in
set_option maxHeartbeats 1000000 in
theorem section_bound (s : Γ(H,⊤)) (T : Finset (FinitePlace K)) (v : Moving.Place T) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : V.R →ₐ[K] K,
      let x := chartPoint V.i V.hi g
      let a := valOf d.b s x.val trivial
      a ≠ 0 → d.normAt x a T v ≤ C := by
  dsimp only
  by_contra! hno
  choose g hn h using fun n : ℕ => hno ((n:ℝ)+1) (by positivity)
  let t := fun n => chartPoint V.i V.hi (g n)
  obtain ⟨y,hy,⟨U,hu,c,hc,hd⟩,_⟩ := control d d setup hl hl T v g
  obtain ⟨r,hr⟩ := regular_ratio d.b U.t U.gen s
  obtain ⟨m,hm,hz⟩ := regular_bound t (absolute v) y hy U.U hu r
  obtain ⟨n,⟨⟨hn',hd'⟩,⟨_,hz'⟩⟩,he⟩ := ((hd.and hz).and
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (c*m)) |>.filter_mono Nat.hyperfilter_le_atTop)).exists
  have hh : valOf d.b s (t n).val trivial =
      scalar (evalAt (t n).val) U.U hn' r * U.value d (t n) hn' := by
    change evalAt (t n).val (d.b _ (germ _ s _ trivial)) = _
    rw [← hr _ hn',map_smul,smul_eq_mul,map_mul]
    rfl
  apply (h n).not_ge
  refine (hd' _ (hn n)).trans ?_
  rw [(div_eq_iff (U.nonzero d setup (t n) hn')).mpr hh]
  exact (mul_le_mul_of_nonneg_left hz' hc.le).trans (he.trans (le_add_of_nonneg_right zero_le_one))

include setup hl in
set_option maxHeartbeats 1000000 in
theorem chart_lower (hd : IntegralGenerators V.i V.hi V.ι d κ₀) :
    ∃ C : ℝ, ∀ g : V.R →ₐ[K] K,
      C ≤ Module.finrank ℚ K * d.height (chartPoint V.i V.hi g) := by
  obtain ⟨J,hJ,s,u,_,_,_,_,_,⟨j,hj⟩,hs⟩ := hd
  choose M _ hm using section_bound d setup hl (restrictSection d.m (s j)) ∅
  refine ⟨-(∑ w, weight w * Real.log (M w)),fun g => ?_⟩
  let t := chartPoint V.i V.hi g
  let a := d.sections t s j
  obtain ⟨c,hc,he⟩ := hs g
  have ha : a ≠ 0 := by unfold a t; rw [he j,hj,map_one,mul_one]; exact hc
  rw [← d.degree_height t a setup hl ha ∅]
  have h := auxiliary_lower d t a ∅ ha M (fun w => hm w g ha)
  refine h.trans (le_add_of_nonneg_left (away_nonneg ∅ (d.finite_support t a setup hl ha) ?_))
  intro v _
  obtain ⟨r,hr⟩ := d.equation_exists t a setup hl ha v
  obtain ⟨hp,he'⟩ := d.equation_log t a setup hl ha v hr
  rw [he']
  exact neg_nonneg.mpr (Real.log_nonpos hp.le (d.integral_equation t setup hl (s j) v hr))

end Cover
end RPH.ModelHeight
