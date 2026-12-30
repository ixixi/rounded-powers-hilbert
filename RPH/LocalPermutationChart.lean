module

public import RPH.RationalCover
public import Mathlib.Analysis.Complex.SqrtDeriv

@[expose] public section


/-! Inverse charts for simple roots and for ordinary double points. -/
noncomputable section
open Polynomial Topology Filter
namespace RPH.LocalPermutation

variable {p q P : ℂ[X]} {a b : ℂ} {k : ℕ}

structure Chart (p q : ℂ[X]) (b a : ℂ) (k : ℕ) where
  inv : OpenPartialHomeomorph ℂ ℂ
  zero : 0 ∈ inv.source
  at_zero : inv 0 = a
  valid : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ inv.source ∧ q.eval (inv z) ≠ 0 ∧
    p.eval (inv z) / q.eval (inv z) = b + z ^ k

theorem chart_of_coord {u : ℂ → ℂ} {du : ℂ} (hd : HasStrictDerivAt u du a)
    (hne : du ≠ 0) (hz : u a = 0) (hq : q.eval a ≠ 0)
    (he : ∀ x : ℂ, q.eval x ≠ 0 → p.eval x / q.eval x = b + (u x)^k) :
    Nonempty (Chart p q b a k) := by
  have h := hd.hasStrictFDerivAt_equiv hne
  let e := h.toOpenPartialHomeomorph _
  have ha : a ∈ e.source := h.mem_toOpenPartialHomeomorph_source
  have hb : (0 : ℂ) ∈ e.target := (show e a = 0 from hz) ▸ e.map_source ha
  have hc : e.symm 0 = a := by rw [← show e a = 0 from hz, e.left_inv ha]
  refine ⟨⟨e.symm,hb,hc,?_⟩⟩
  have ht : ContinuousAt (fun z => q.eval (e.symm z)) 0 :=
    q.continuous.continuousAt.comp (e.continuousAt_symm hb)
  filter_upwards [e.open_target.mem_nhds hb,ht.eventually_ne (by rwa [hc])] with z hm hn
  refine ⟨hm,hn,(he _ hn).trans ?_⟩
  change b + (e (e.symm z)) ^ k = _
  rw [e.right_inv hm]

theorem simple_chart (hq : q.eval a ≠ 0) (hp : (p - C b * q).eval a = 0)
    (hd : (p - C b * q).derivative.eval a ≠ 0) : Nonempty (Chart p q b a 1) := by
  let P := p - C b * q
  refine chart_of_coord ((P.hasStrictDerivAt a).div (q.hasStrictDerivAt a) hq)
    ?_ ?_ hq ?_
  · dsimp only [P]
    rw [hp, zero_mul, sub_zero]
    exact div_ne_zero (mul_ne_zero hd hq) (pow_ne_zero _ hq)
  · simp only [Pi.div_apply,P,hp,zero_div]
  · intro x hn
    dsimp only [P]
    rw [pow_one,Pi.div_apply,eval_sub,eval_mul,eval_C,sub_div,mul_div_cancel_right₀ _ hn]
    ring

theorem sqrt_square (x : ℂ) : x.sqrt ^ 2 = x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [sqrt_eq_exp hx, sq, ← Complex.exp_add, add_halves, Complex.exp_log hx]

theorem scaled_sqrt {f : ℂ → ℂ} {d : ℂ} (hd : HasStrictDerivAt f d a)
    (hn : f a ≠ 0) : ∃ g : ℂ → ℂ, ∃ d' : ℂ, HasStrictDerivAt g d' a ∧
    g a ≠ 0 ∧ ∀ x, g x ^ 2 = f x := by
  let g := fun x => (f a).sqrt * (f x / f a).sqrt
  have hs : f a / f a ∈ Complex.slitPlane := by rw [div_self hn]; exact Complex.one_mem_slitPlane
  have hg : ∀ x, g x ^ 2 = f x := by
    intro x
    rw [show g x = _ from rfl, mul_pow, sqrt_square, sqrt_square, mul_div_cancel₀ _ hn]
  refine ⟨g,_,((Complex.hasStrictDerivAt_sqrt hs).comp (h := fun x => f x / f a) a
    (hd.div_const (f a))).const_mul (f a).sqrt,?_,hg⟩
  intro he
  apply hn
  rw [← hg a,he]
  norm_num

theorem double_chart (hq : q.eval a ≠ 0) (hp : p - C b * q = (X - C a)^2 * P)
    (hn : P.eval a ≠ 0) : Nonempty (Chart p q b a 2) := by
  obtain ⟨g,d,hg,hga,he⟩ := scaled_sqrt
    ((P.hasStrictDerivAt a).div (q.hasStrictDerivAt a) hq) (div_ne_zero hn hq)
  have hx : HasStrictDerivAt (fun x => x - a) 1 a := (hasStrictDerivAt_id a).sub_const a
  refine chart_of_coord (hx.mul hg) ?_ ?_ hq ?_
  · simpa using hga
  · simp
  · intro x hx
    change _ = b + ((x - a) * g x)^2
    rw [mul_pow,he,Pi.div_apply]
    have h := congrArg (eval x) hp
    rw [eval_sub,eval_mul,eval_C,eval_mul,eval_pow,eval_sub,eval_X,eval_C] at h
    rw [← mul_div_assoc, ← h, sub_div, mul_div_cancel_right₀ _ hx]
    ring

end RPH.LocalPermutation
