module

public import RPH.ModelHeightMetric
public import RPH.ModelHeightLocal

@[expose] public section


/-! Compare the lattice normalization with local equations on K.
The common global denominator is the absolute degree of K. -/
noncomputable section
open Filter CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {K : Type} [Field K] [NumberField K]
    {X : Scheme.{0}} {π : X ⟶ sp K} {L : X.Modules}

namespace Metric
variable (d : Metric π L) (x : Pt π K) (a : K)

/-- Local terms before dividing by the absolute degree. -/
def finite (v : FinitePlace K) : ℝ :=
  logAbsoluteNorm v.maximalIdeal * ord d.m d.b x v.maximalIdeal a

def arch (w : InfinitePlace K) : ℝ :=
  -((w.mult : ℝ) * Real.log (d.H.scale (spMap w.embedding ≫ x.val) * ‖w.embedding a‖))

def included (S : Finset (FinitePlace K)) : ℝ :=
  (∑ v ∈ S, d.finite x a v) + ∑ w, d.arch x a w

theorem norm_order (w : Primes K) (r : K) (n : ℤ)
    (hn : w.valuation K r = WithZero.exp (-n)) :
    0 < FinitePlace.mk w r ∧ logAbsoluteNorm w * n = -Real.log (FinitePlace.mk w r) := by
  have hp : (0:ℝ) < w.asIdeal.absNorm := by
    exact_mod_cast zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm w)
  rw [FinitePlace.mk_apply,FinitePlace.norm_embedding',hn,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero, WithZero.log_exp]
  push_cast
  refine ⟨by positivity,?_⟩
  rw [logAbsoluteNorm,Real.log_zpow,Int.cast_neg]
  ring

variable [AlgebraicGeometry.IsIntegral X] [IsProper π] (setup : Setup) (hL : IsLine L) (ha : a ≠ 0)

include setup hL ha in
theorem finite_support : Function.HasFiniteSupport (d.finite x a) := by
  have h := (((setup.arithmetic π).weil L hL).orders d.m d.b x).finite a ha
  apply (h.preimage FinitePlace.maximalIdeal_injective.injOn).subset
  intro v hv
  change ord d.m d.b x v.maximalIdeal a ≠ 0
  intro e
  exact hv (by simp [finite,e])

/- The scalar in any integral frame at the reduction recovers exactly the
finite summand of the height, with the sign of the negative log norm. -/
include setup hL ha in
theorem local_equation (v : FinitePlace K)
    (y : sp (Ov v.maximalIdeal) ⟶ d.m.Y) (hy : Extends d.m x v.maximalIdeal y)
    (U : d.m.Y.Opens) (hyU : supp y ∈ U)
    (s : Γ(d.m.ext, U)) (hs : ∀ z hz, Generates d.m.ext s z hz) :
    ∃ hx, let r := a / OAI.NumberTheory.Vojta.value d.b (restrictSection d.m s) x.val hx
          0 < v r ∧ d.finite x a v = -Real.log (v r) := by
  have h := (((setup.arithmetic π).weil L hL).orders d.m d.b x).order a ha v.maximalIdeal
  obtain ⟨hx,hx'⟩ := (h _).mpr rfl y hy U hyU s hs
  let r := a / OAI.NumberTheory.Vojta.value d.b (restrictSection d.m s) x.val hx
  have he : v.maximalIdeal.valuation K r = WithZero.exp (-ord d.m d.b x v.maximalIdeal a) := by
    rw [← v.maximalIdeal.valuedAdicCompletion_eq_valuation']
    exact hx'
  have h' := norm_order _ _ _ he
  rw [FinitePlace.mk_maximalIdeal] at h'
  exact ⟨hx,h'⟩

/-- The coefficient of the given vector in a model frame at the reduction. -/
def Equation (v : FinitePlace K) (r : K) : Prop :=
  ∃ (y : sp (Ov v.maximalIdeal) ⟶ d.m.Y) (_ : Extends d.m x v.maximalIdeal y)
    (U : d.m.Y.Opens) (_ : supp y ∈ U) (s : Γ(d.m.ext, U))
    (_ : ∀ z hz, Generates d.m.ext s z hz) (hx : supp x.val ∈ d.m.j ⁻¹ᵁ U),
    r = a / OAI.NumberTheory.Vojta.value d.b (restrictSection d.m s) x.val hx

include setup hL ha in
theorem equation_exists (v : FinitePlace K) : ∃ r, d.Equation x a v r := by
  obtain ⟨y,hy,_⟩ := (((setup.arithmetic π).weil L hL).orders d.m d.b x).extendsOne v.maximalIdeal
  obtain ⟨U,hu,s,hs⟩ := (setup.line _).frame d.m.ext d.m.line (supp y)
  obtain ⟨hx,_⟩ := d.local_equation x a setup hL ha v y hy U hu s hs
  exact ⟨_,y,hy,U,hu,s,hs,hx,rfl⟩

include setup hL ha in
theorem equation_log (v : FinitePlace K) {r : K} (hr : d.Equation x a v r) :
    0 < v r ∧ d.finite x a v = -Real.log (v r) := by
  obtain ⟨y,hy,U,hu,s,hs,hx,rfl⟩ := hr
  obtain ⟨_,h⟩ := d.local_equation x a setup hL ha v y hy U hu s hs
  exact h

include setup hL ha in
theorem degree_height (S : Finset (FinitePlace K)) :
    away S (d.finite x a) + d.included x a S = Module.finrank ℚ K * d.height x := by
  have h := ((setup.arithmetic π).weil L hL).exactHeight d.m d.b d.H
  obtain ⟨g,hg⟩ := h
  have eq : d.height x = formula d.m d.b d.H x a :=
    (hg x 1 one_ne_zero).trans (hg x a ha).symm
  have hs : (∑ᶠ v, d.finite x a v) =
      ∑ᶠ w, logAbsoluteNorm w * (ord d.m d.b x w a : ℝ) :=
    finsum_comp_equiv (f := fun w : Primes K => logAbsoluteNorm w * (ord d.m d.b x w a : ℝ))
      (FinitePlace.equivHeightOneSpectrum (K := K))
  have hn : (Module.finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  rw [away,included,eq,formula,hs,mul_div_cancel₀ _ hn]
  simp only [arch,Finset.sum_neg_distrib]
  ring

end Metric
end RPH.ModelHeight
