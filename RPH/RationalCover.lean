module

public import RPH.RationalCoverBase
public import RPH.RationalCoverTopology
public import RPH.LabelTransportMap
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

@[expose] public section


/-! The rational function on the punctured line and its actual monodromy. -/
noncomputable section
open Polynomial
namespace RPH.RationalCover

variable {p q : ℂ[X]} {V : Finset ℂ} {d : ℕ}

theorem open_locus : IsOpen (locus p q V) := by
  rcases (locus p q V).eq_empty_or_nonempty with he | ⟨z, hz⟩
  · rw [he]; exact isOpen_empty
  · exact isClosed_compl_iff.mp (finite_compl ⟨z, hz⟩).isClosed

theorem Regular.deriv_ne (h : Regular p q V d) (z : ℂ) (hz : z ∈ locus p q V) :
    (p.derivative.eval z * q.eval z - p.eval z * q.derivative.eval z) / q.eval z ^ 2 ≠ 0 := by
  have hq := hz.1
  have he := h.simple ⟨p.eval z / q.eval z, hz.2⟩ z ((eval_zero_iff hq).mpr rfl)
  rw [map_sub, derivative_C_mul, eval_sub, eval_mul, eval_C] at he
  refine div_ne_zero (fun hn => he ?_) (pow_ne_zero _ hq)
  change p.derivative.eval z - (p.eval z / q.eval z) * q.derivative.eval z = 0
  rw [div_mul_eq_mul_div, sub_eq_zero, eq_div_iff hq]
  exact sub_eq_zero.mp hn

theorem Regular.localOn (h : Regular p q V d) :
    IsLocalHomeomorphOn (fun z => p.eval z / q.eval z) (locus p q V) := by
  intro z hz
  have hd := ((p.hasStrictDerivAt z).div (q.hasStrictDerivAt z) hz.1).hasStrictFDerivAt_equiv
    (h.deriv_ne z hz)
  exact ⟨hd.toOpenPartialHomeomorph _, hd.mem_toOpenPartialHomeomorph_source, rfl⟩

theorem Regular.localProjection (h : Regular p q V d) :
    IsLocalHomeomorph (projection p q V) := by
  have hbase : IsLocalHomeomorph (Subtype.val : Base V → ℂ) :=
    V.finite_toSet.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hsrc : IsLocalHomeomorph (Subtype.val : Total p q V → ℂ) :=
    open_locus.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hcomp : IsLocalHomeomorph ((Subtype.val : Base V → ℂ) ∘ projection p q V) :=
    isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
      (h.localOn.comp hsrc.isLocalHomeomorphOn fun z _ => z.property)
  exact hcomp.of_comp hbase (hcomp.continuous.subtype_mk _)

theorem Regular.covering (h : Regular p q V d) :
    IsCoveringMap (projection p q V) :=
  covering_of_constant_fiber h.localProjection h.finite fun x y =>
    (h.card x).trans (h.card y).symm

theorem Regular.transitive (h : Regular p q V d) (t : Base V) :
    ∀ x y, ∃ g ∈ (h.covering.monodromyPerm t).range, g x = y := by
  intro x y
  let _ := pathConnected_of_point x.val
  exact transitive_of_connected h.covering t x y

theorem Regular.sheetTransitive (h : Regular p q V d) (t : Base V) {I A : Type*}
    (e : Fiber p q V t ≃ I × A) :
    Product.SheetTransitive (LabelTransport.change e (h.covering.monodromyPerm t).range) :=
  LabelTransport.transitive_change (h.transitive t) e

theorem Regular.generated_transitive (h : Regular p q V d) (t : Base V) {J : Type*}
    (γ : J → FundamentalGroup (Base V) t) (hg : Subgroup.closure (Set.range γ) = ⊤) :
    ∀ x y, ∃ g ∈ Subgroup.closure (Set.range (h.covering.monodromyPerm t ∘ γ)), g x = y := by
  rw [Set.range_comp, ← MonoidHom.map_closure, hg, Subgroup.map_top]
  exact h.transitive t

end RPH.RationalCover
