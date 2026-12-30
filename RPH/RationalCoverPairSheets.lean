module

public import RPH.RationalCoverPair
public import RPH.LabelTransportPair
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section


/-! The actual fibre of the reciprocal composite, including its covering degree. -/
noncomputable section
open Polynomial Equiv RPH.LabelTransport
namespace RPH.RationalCover

variable {f : ℂ[X]} {V W : Finset ℂ} {d N : ℕ} {t : Base V} {I : Type*}

def Over.pairFiber (hw : Over f V W) (N : ℕ) (a : ↥(hw.project N ⁻¹' {t})) :
    Fiber f 1 V t := ⟨hw.middle (projection (pairP N) (pairQ N) W a.val), a.property⟩

theorem Over.pairFiber_val (hw : Over f V W) (a : ↥(hw.project N ⁻¹' {t})) :
    (hw.pairFiber N a).val.val = a.val.val ^ N + (a.val.val ^ N)⁻¹ :=
  pair_ratio a.val.property.1

theorem Over.pair_transport (hw : Over f V W) (h : Regular f 1 V d)
    (g : IsCoveringMap (hw.project N)) (γ : FundamentalGroup (Base V) t)
    (a : ↥(hw.project N ⁻¹' {t})) :
    hw.pairFiber N (g.monodromyPerm t γ a) =
      h.covering.monodromyPerm t γ (hw.pairFiber N a) := by
  let π := hw.middle ∘ projection (pairP N) (pairQ N) W
  have hc : Continuous π := hw.middle.continuous.comp
    ((((pairP N).continuous.comp continuous_subtype_val).div
      ((pairQ N).continuous.comp continuous_subtype_val) fun x => x.property.1).subtype_mk _)
  exact Subtype.ext (transport g h.covering π hc (fun _ => rfl)
    γ.asHom a (hw.pairFiber N a) rfl)

theorem pair_ne (hN : 0 < N) (a : Total (pairP N) (pairQ N) W) : a.val ≠ 0 := by
  have h : (pairQ N).eval a.val ≠ 0 := a.property.1
  rw [power_eval, eval_X] at h
  exact fun hh => h (by rw [hh, zero_pow hN.ne'])

def Over.unpair (hw : Over f V W) (N : ℕ) (e : I ≃ Fiber f 1 V t)
    (z : PairSheets N (values e)) : ↥(hw.project N ⁻¹' {t}) := by
  have hq : (pairQ N).eval z.val.2 ≠ 0 := by
    rw [pairQ, power_eval, eval_X]
    exact pow_ne_zero _ z.property.1
  have he : f.eval (values e z.val.1) = t.val := by
    have h := fiber_eq t (e z.val.1)
    rw [eval_one, div_one] at h
    exact h
  have ha : z.val.2 ∈ locus (pairP N) (pairQ N) W := by
    refine ⟨hq, ?_⟩
    rw [pair_ratio hq, z.property.2, hw, he]
    exact t.property
  refine ⟨⟨z.val.2, ha⟩, Subtype.ext ?_⟩
  rw [hw.project_eval]
  exact (congrArg f.eval z.property.2).trans he

def Over.pairSheets (hw : Over f V W) (N : ℕ) (hN : 0 < N) (e : I ≃ Fiber f 1 V t) :
    ↥(hw.project N ⁻¹' {t}) ≃ PairSheets N (values e) where
  toFun a := ⟨(e.symm (hw.pairFiber N a), a.val.val), pair_ne hN a.val, by
    dsimp only [values]
    rw [apply_symm_apply, hw.pairFiber_val]⟩
  invFun z := hw.unpair N e z
  left_inv _ := rfl
  right_inv z := by
    apply Subtype.ext
    refine Prod.ext (e.symm_apply_eq.mpr (fiber_ext ?_)) rfl
    rw [hw.pairFiber_val]
    exact z.property.2

theorem fiber_avoids (t : Base V) {x : ℂ} (hx : f.eval x ∈ V) (a : Fiber f 1 V t) :
    a.val.val ≠ x := by
  intro he
  have h := fiber_eq t a
  rw [he, eval_one, div_one] at h
  exact t.property (h ▸ hx)

theorem Over.card (hw : Over f V W) (h : Regular f 1 V d)
    (hp : f.eval 2 ∈ V) (hm : f.eval (-2) ∈ V) (hN : 0 < N) (t : Base V) :
    Nat.card ↥(hw.project N ⁻¹' {t}) = d * (2 * N) := by
  let _ : NeZero N := ⟨hN.ne'⟩
  let e := Equiv.refl (Fiber f 1 V t)
  choose r hr he using fun i => pair_origin N (values e i)
  let b := pairChart (Complex.isPrimitiveRoot_exp N hN.ne') hr he
    (fiber_avoids t hp) (fiber_avoids t hm)
  rw [Nat.card_congr (hw.pairSheets N hN e), ← Nat.card_congr b, Nat.card_prod, h.card,
    Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
    Nat.card_eq_fintype_card (α := ZMod N), ZMod.card]

theorem Over.covering (hw : Over f V W) (h : Regular f 1 V d)
    (hp : f.eval 2 ∈ V) (hm : f.eval (-2) ∈ V) (hN : 0 < N) :
    IsCoveringMap (hw.project N) := by
  have hcard := hw.card h hp hm hN
  refine covering_of_constant_fiber (hw.localProject h hp hm hN) ?_
    (fun x y => (hcard x).trans (hcard y).symm)
  intro t
  rcases (hw.project N ⁻¹' {t}).eq_empty_or_nonempty with he | ⟨a, ha⟩
  · rw [he]; exact Set.finite_empty
  · have hd : 0 < d := by
      rw [← h.card t]
      exact Nat.card_pos_iff.mpr ⟨⟨hw.pairFiber N ⟨a, ha⟩⟩, h.finite t⟩
    exact (Nat.card_pos_iff.mp ((hcard t).symm ▸ Nat.mul_pos hd (Nat.mul_pos (by decide) hN) :
      0 < Nat.card ↥(hw.project N ⁻¹' {t}))).2

theorem Over.transitive (hw : Over f V W) (hp : f.eval 2 ∈ V)
    (hm : f.eval (-2) ∈ V) (hN : 0 < N) (g : IsCoveringMap (hw.project N)) (t : Base V) :
    ∀ x y, ∃ k ∈ (g.monodromyPerm t).range, k x = y := by
  let _ := (hw.inner hp hm hN).pathConnected (Nat.mul_pos (by decide) hN)
  exact transitive_of_connected g t

end RPH.RationalCover
