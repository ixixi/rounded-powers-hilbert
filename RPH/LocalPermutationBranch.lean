module

public import RPH.LocalPermutationPattern
public import RPH.LocalPermutationValues

@[expose] public section


/-! The local permutations in an arbitrary labelling of the original fibre. -/
noncomputable section
open Polynomial Equiv Topology RPH.RationalCover
open RPH.Meridian (Based)
open scoped Classical
namespace RPH.LocalPermutation

variable {E : Type} [TopologicalSpace E] {V : Finset ℂ} {π : E → Base V}
  {p q : ℂ[X]} {d : ℕ} {v : ↥V} {t : Base V} {J : Type} {L : Type*} [DecidableEq L]

def Crossing (h : Regular p q V d) (D : Tower p q π)
    (e : L ≃ Fiber p q V t) (γ : FundamentalGroup (Base V) t) : Prop :=
  ∃ u w : L, u ≠ w ∧ (∀ i, h.covering.monodromyPerm t γ (e i) = e (swap u w i)) ∧
    (∀ y : π ⁻¹' {t}, e.symm (D.block y) ≠ u → e.symm (D.block y) ≠ w →
      D.cov.monodromyPerm t γ y = y) ∧
    ∀ y : π ⁻¹' {t}, D.cov.monodromyPerm t γ (D.cov.monodromyPerm t γ y) = y

def Single (D : Tower p q π)
    (e : L ≃ Fiber p q V t) (γ : FundamentalGroup (Base V) t) : Prop :=
  ∃ w : L, ∀ y : π ⁻¹' {t}, e.symm (D.block y) ≠ w → D.cov.monodromyPerm t γ y = y

theorem exchange_involutive (i : J ⊕ Bool) : exchange J (exchange J i) = i :=
  DFunLike.congr_fun (swap_swap _ _) i

theorem crossing_of_pattern (h : Regular p q V d) (D : Tower p q π)
    (e : L ≃ Fiber p q V t) (b : Based t v) (j : J ⊕ Bool ≃ Fiber p q V t)
    (x : J ⊕ Bool → ℂ) (ht : Pattern h D j (exchange J) x b.loop)
    (ho : ∀ i, OrdinaryAt (fun z => (D.r z).val) (x i)) : Crossing h D e b.cls := by
  let f := j.trans e.symm
  let i : J ⊕ Bool := .inr false
  let k : J ⊕ Bool := .inr true
  have hf (a) : e (f a) = j a := apply_symm_apply _ _
  refine ⟨f i,f k,f.injective.ne (by simp [i,k]),?_,?_,?_⟩
  · intro a
    obtain ⟨r,rfl⟩ := f.surjective a
    rw [← f.injective.map_swap,hf,hf]
    exact ht.1 r
  · intro y hu hw
    let a := j.symm (D.block y)
    have ha : D.block y = j a := (apply_symm_apply _ _).symm
    have hi : f a = e.symm (D.block y) := congrArg e.symm ha.symm
    exact (ht.2 a y ha (ho a)).1
      (swap_apply_of_ne_of_ne (fun h => hu (hi.symm.trans (congrArg f h)))
        (fun h => hw (hi.symm.trans (congrArg f h))))
  · intro y
    obtain ⟨a,ha⟩ := j.surjective (D.block y)
    exact (ht.2 a y ha.symm (ho a)).2

theorem Branch.crossing (h : Regular p q V d) (D : Tower p q π)
    (e : L ≃ Fiber p q V t) (hB : Branch p q d v.val)
    (ho : ∀ a, (p - C v.val * q).eval a = 0 → OrdinaryAt (fun z => (D.r z).val) a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b : Based t v, b.radius.r < δ → Crossing h D e b.cls := by
  obtain ⟨hM,a,ha⟩ := hB
  obtain ⟨P,hd,hs,⟨A⟩,hx⟩ := ha.charts hM.den
  let J := ↥(P.rootSet ℂ)
  let x : J → ℂ := Subtype.val
  let S := branched (fun i : J => Classical.choice (hx i).2.2)
    (show Function.Injective x from Subtype.val_injective) (fun i => (hx i).1) A
  have hc : Nat.card (J ⊕ Bool) = d := by
    rw [Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_bool]
    exact (congrArg (· + 2) (simple_roots hs).1).trans (hd.trans hM.degree)
  obtain ⟨δ,hδ,hh⟩ := S.pattern h D hc exchange_involutive t
  refine ⟨δ,hδ,?_⟩
  intro b hb
  obtain ⟨j,hj⟩ := hh b hb
  refine crossing_of_pattern h D e b j _ hj ?_
  rintro (i|_)
  · exact ho _ (hx i).2.1
  · exact ho _ ha.root

theorem Unbranched.pattern (h : Regular p q V d) (D : Tower p q π)
    (hB : Unbranched p q d v.val) (t : Base V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b : Based t v, b.radius.r < δ →
      ∃ e : ↥((p - C v.val * q).rootSet ℂ) ≃ Fiber p q V t,
        Pattern h D e 1 Subtype.val b.loop := by
  obtain ⟨hM,hs⟩ := hB
  obtain ⟨hc,hx⟩ := simple_roots hs
  let S := ordinary (fun i => Classical.choice
      (simple_chart (hM.den _ (hx i).1) (hx i).1 (hx i).2)) Subtype.val_injective
  exact S.pattern h D (Nat.card_eq_fintype_card.trans (hc.trans hM.degree)) (fun _ => rfl) t

omit [DecidableEq L] in
theorem Unbranched.single (h : Regular p q V d) (D : Tower p q π)
    (e : L ≃ Fiber p q V t) (hB : Unbranched p q d v.val) (a : ℂ)
    (ha : (p - C v.val * q).eval a = 0)
    (ho : ∀ x, (p - C v.val * q).eval x = 0 → x ≠ a →
      OrdinaryAt (fun z => (D.r z).val) x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b : Based t v, b.radius.r < δ →
      Single D e b.cls ∧ ∀ y, h.covering.monodromyPerm t b.cls y = y := by
  obtain ⟨δ,hδ,hh⟩ := hB.pattern h D t
  refine ⟨δ,hδ,?_⟩
  intro b hb
  obtain ⟨j,hj⟩ := hh b hb
  let i : (p - C v.val * q).rootSet ℂ := ⟨a,(mem_rootSet_of_ne hB.2.ne_zero).mpr ha⟩
  constructor
  · refine ⟨e.symm (j i),?_⟩
    intro y hy
    obtain ⟨l,hl⟩ := j.surjective (D.block y)
    have hn : l.val ≠ a := fun he => hy
      (congrArg e.symm (hl.symm.trans (congrArg j (Subtype.ext he))))
    exact (hj.2 l y hl.symm (ho _ (((simple_roots hB.2).2 l).1) hn)).1 rfl
  · intro y
    obtain ⟨l,rfl⟩ := j.surjective y
    exact hj.1 l

end RPH.LocalPermutation
