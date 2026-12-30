module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section


/-! Fibres over the complement of the finite exceptional values of a rational function. -/
noncomputable section
open Polynomial
namespace RPH.RationalCover

def locus (p q : ℂ[X]) (V : Finset ℂ) : Set ℂ :=
  {z | q.eval z ≠ 0 ∧ p.eval z / q.eval z ∉ V}

abbrev Base (V : Finset ℂ) := ↥((↑V : Set ℂ)ᶜ)

abbrev Total (p q : ℂ[X]) (V : Finset ℂ) := ↥(locus p q V)

def projection (p q : ℂ[X]) (V : Finset ℂ) (z : Total p q V) : Base V :=
  ⟨p.eval z.val / q.eval z.val, z.property.2⟩

abbrev Fiber (p q : ℂ[X]) (V : Finset ℂ) (t : Base V) :=
  ↥(projection p q V ⁻¹' {t})

structure Regular (p q : ℂ[X]) (V : Finset ℂ) (d : ℕ) : Prop where
  nonzero : ∀ t : Base V, p - C (t : ℂ) * q ≠ 0
  degree : ∀ t : Base V, (p - C (t : ℂ) * q).natDegree = d
  simple : ∀ (t : Base V) (z : ℂ), (p - C (t : ℂ) * q).eval z = 0 →
    (p - C (t : ℂ) * q).derivative.eval z ≠ 0
  den : ∀ (t : Base V) (z : ℂ), (p - C (t : ℂ) * q).eval z = 0 → q.eval z ≠ 0

variable {p q : ℂ[X]} {V : Finset ℂ} {d : ℕ}

theorem eval_zero_iff {z t : ℂ} (hz : q.eval z ≠ 0) :
    (p - C t * q).eval z = 0 ↔ p.eval z / q.eval z = t := by
  rw [eval_sub, eval_mul, eval_C, sub_eq_zero, div_eq_iff hz]

theorem fiber_eq (t : Base V) (z : Fiber p q V t) :
    p.eval z.val.val / q.eval z.val.val = (t : ℂ) :=
  congrArg Subtype.val (show projection p q V z.val = t from z.property)

theorem fiber_root (t : Base V) (z : Fiber p q V t) :
    (p - C (t : ℂ) * q).eval z.val.val = 0 :=
  (eval_zero_iff z.val.property.1).mpr (fiber_eq t z)

def mkFiber (t : Base V) (z : ℂ) (hz : q.eval z ≠ 0)
    (he : p.eval z / q.eval z = (t : ℂ)) : Fiber p q V t :=
  ⟨⟨z, hz, he.symm ▸ (show (t : ℂ) ∉ V from t.property)⟩, Subtype.ext he⟩

theorem fiber_ext {t : Base V} {x y : Fiber p q V t} (h : x.val.val = y.val.val) : x = y :=
  Subtype.ext (Subtype.ext h)

theorem Regular.separable (h : Regular p q V d) (t : Base V) :
    (p - C (t : ℂ) * q).Separable := by
  rw [Separable, isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
  intro z
  exact or_iff_not_imp_left.mpr fun hz => h.simple t z (not_ne_iff.mp hz)

def Regular.rootEquiv (h : Regular p q V d) (t : Base V) :
    Fiber p q V t ≃ (p - C (t : ℂ) * q).rootSet ℂ where
  toFun z := ⟨z.val.val, (mem_rootSet_of_ne (h.nonzero t)).mpr
    (fiber_root t z)⟩
  invFun z := by
    have hz := (mem_rootSet_of_ne (h.nonzero t)).mp z.property
    exact mkFiber t z (h.den t z hz) ((eval_zero_iff (h.den t z hz)).mp hz)
  left_inv _ := rfl
  right_inv _ := rfl

theorem Regular.finite (h : Regular p q V d) (t : Base V) :
    (projection p q V ⁻¹' {t}).Finite :=
  Finite.of_injective _ (h.rootEquiv t).injective

theorem Regular.card (h : Regular p q V d) (t : Base V) : Nat.card (Fiber p q V t) = d := by
  rw [Nat.card_congr (h.rootEquiv t), Nat.card_eq_fintype_card,
    card_rootSet_eq_natDegree (h.separable t) (IsAlgClosed.splits _), h.degree t]

theorem Regular.surjective (h : Regular p q V d) (hd : 0 < d) :
    Function.Surjective (projection p q V) := by
  intro t
  have hp : 0 < Nat.card (Fiber p q V t) := by rw [h.card t]; exact hd
  obtain ⟨z⟩ := (Nat.card_pos_iff.mp hp).1
  exact ⟨z.val, z.property⟩

theorem finite_compl (z : Total p q V) : ((locus p q V)ᶜ).Finite := by
  have hq : q ≠ 0 := by intro hh; subst q; exact z.property.1 (eval_zero)
  have hp (t : ℂ) (ht : t ∈ V) : p - C t * q ≠ 0 := by
    intro hu
    have hv := (eval_zero_iff (p := p) (t := t) z.property.1).mp (by rw [hu, eval_zero])
    exact z.property.2 (hv.symm ▸ ht)
  have hf : (⋃ t ∈ (↑V : Set ℂ), {x | (p - C t * q).IsRoot x}).Finite :=
    V.finite_toSet.biUnion fun t ht => finite_setOfPred_isRoot (hp t ht)
  refine ((finite_setOfPred_isRoot hq).union hf).subset ?_
  intro x hx
  by_cases he : q.eval x = 0
  · exact Or.inl he
  · exact Or.inr (Set.mem_iUnion₂.mpr ⟨p.eval x / q.eval x, Classical.byContradiction fun ht =>
      hx ⟨he, ht⟩, (eval_zero_iff he).mpr rfl⟩)

theorem pathConnected_of_point (z : Total p q V) : PathConnectedSpace (Total p q V) := by
  have h := (finite_compl z).countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)
  rw [compl_compl] at h
  exact isPathConnected_iff_pathConnectedSpace.mp h

theorem Regular.pathConnected (h : Regular p q V d) (hd : 0 < d) :
    PathConnectedSpace (Total p q V) := by
  obtain ⟨t, ht⟩ := V.finite_toSet.exists_notMem
  obtain ⟨z, _⟩ := h.surjective hd ⟨t, ht⟩
  exact pathConnected_of_point z

end RPH.RationalCover
