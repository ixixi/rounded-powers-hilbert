module

public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.AbsoluteValue.Basic

@[expose] public section


/-! Bounded sequences in the ultrapower define a valuation ring.
The absolute value may be archimedean. -/
noncomputable section
open Filter
open scoped Classical
namespace RPH.ModelHeight
namespace Bounded
variable {K R : Type} [Field K] [CommRing R]

abbrev atInfinity : Filter ℕ := hyperfilter ℕ
abbrev Star (K : Type) := Germ atInfinity K

def sequence (f : ℕ → R →+* K) : R →+* Star K where
  toFun x := (fun n => f n x : ℕ → K)
  map_one' := Germ.coe_eq.mpr (Eventually.of_forall fun n => map_one (f n))
  map_zero' := Germ.coe_eq.mpr (Eventually.of_forall fun n => map_zero (f n))
  map_add' a b := Germ.coe_eq.mpr (Eventually.of_forall fun n => map_add (f n) a b)
  map_mul' a b := Germ.coe_eq.mpr (Eventually.of_forall fun n => map_mul (f n) a b)

def const (K : Type) [Field K] : K →+* Star K := sequence fun _ => RingHom.id K

variable (v : AbsoluteValue K ℝ)

def Limited (x : Star K) : Prop := ∃ b : ℝ, Germ.LiftPred (fun u => v u ≤ b) x

theorem limited_coe (x : ℕ → K) :
    Limited v (x : Star K) ↔ ∃ b : ℝ, ∀ᶠ n in atInfinity, v (x n) ≤ b := Iff.rfl

theorem limited_const (x : K) : Limited v (const K x) :=
  ⟨v x,Germ.liftPred_const le_rfl⟩

def ring : ValuationSubring (Star K) where
  carrier := {x | Limited v x}
  zero_mem' := by change Limited v 0; simpa only [map_zero] using limited_const v 0
  one_mem' := by change Limited v 1; simpa only [map_one] using limited_const v 1
  neg_mem' := by
    intro x
    refine Germ.inductionOn x fun a h => ?_
    obtain ⟨b,hb⟩ := (limited_coe v a).mp h
    refine (limited_coe v fun n => -a n).mpr ⟨b,hb.mono ?_⟩
    intro n hn
    rwa [map_neg_eq_map]
  add_mem' := by
    intro x y
    refine Germ.inductionOn₂ x y fun a b h k => ?_
    obtain ⟨c,hc⟩ := (limited_coe v a).mp h
    obtain ⟨d,hd⟩ := (limited_coe v b).mp k
    refine (limited_coe v fun n => a n + b n).mpr ⟨c+d,?_⟩
    filter_upwards [hc,hd] with n hn hm
    exact (v.add_le _ _).trans (add_le_add hn hm)
  mul_mem' := by
    intro x y
    refine Germ.inductionOn₂ x y fun a b h k => ?_
    obtain ⟨c,hc⟩ := (limited_coe v a).mp h
    obtain ⟨d,hd⟩ := (limited_coe v b).mp k
    refine (limited_coe v fun n => a n * b n).mpr ⟨c*d,?_⟩
    filter_upwards [hc,hd] with n hn hm
    rw [map_mul]
    exact mul_le_mul hn hm (v.nonneg _) ((v.nonneg _).trans hn)
  mem_or_inv_mem' := by
    intro x
    refine Germ.inductionOn x fun a => ?_
    rcases (hyperfilter ℕ).em (fun n => v (a n) ≤ 1) with h|h
    · exact .inl ⟨1,Germ.liftPred_coe.mpr h⟩
    right
    refine (limited_coe v fun n => (a n)⁻¹).mpr ⟨1,?_⟩
    filter_upwards [h] with n hn
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ (le_of_not_ge hn)

def constants : K →+* ring v := (const K).codRestrict (ring v) (limited_const v)

end Bounded
end RPH.ModelHeight
