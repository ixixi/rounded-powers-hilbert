module

public import RPH.GroupLine

@[expose] public section


/-! At each occurring degree, a common field splits all earlier
polynomials and realizes the prescribed geometric group on the new ones. -/
noncomputable section
open Polynomial
open scoped Classical
namespace RPH.Joint
variable {I : Type} [Fintype I] {k : ℕ}

theorem degree_stage (h : Geometric) (d : I → ℕ) (hd : ∀ i, 2 ≤ d i ∧ d i ≤ k)
    (c b : Coeff) (u : I → ℤ) (hc : ∀ i a, c (d i) a ≠ 0) (hu : Distinct d u)
    (r : ℕ) (hr : r ≤ k) (hocc : ∃ i, d i = r) :
    ∃ f : Functions k ℚ →+* RatFunc ℂ,
      (∀ i, d i < r → ((generic (factors d hd c b u i)).map f).Splits) ∧
      Function.Surjective (blocks (fun i : {i // d i = r} =>
        (generic (factors d hd c b u i.val)).map f)) := by
  obtain ⟨i,hi⟩ := hocc
  have hr' := (hd i).1.trans_eq hi
  have hc' : ∀ j, c r j ≠ 0 := by rw [← hi];exact hc i
  cases r with
  | zero => omega
  | succ n =>
    obtain ⟨x,hx⟩ := independent_constants k
    let j : Fin k := (Fin.last n).castLE hr
    obtain ⟨f,hf,hf'⟩ := line_map hx j
    refine ⟨f,fun i ht => factor_constant f j hf' (hd i).2 (Nat.le_of_lt_succ ht) _ _,?_⟩
    let w (l : Fin n) := x (l.castSucc.castLE hr)
    have hw : AlgebraicIndependent ℚ w :=
      hx.comp (fun l : Fin n => l.castSucc.castLE hr)
        (fun a b e => Fin.ext (congrArg (fun i : Fin k => i.val) e))
    let v (l : Fin n) := (c (n+1) l.castSucc : ℂ) * w l + b (n+1) l.castSucc
    have hv : AlgebraicIndependent ℚ v := Critical.affine_independent w hw
      (fun l => c (n+1) l.castSucc) (fun l => b (n+1) l.castSucc) (fun l => hc' _)
    let U (i : {i // d i = n+1}) := u i.val
    have hiU : Function.Injective U := by
      intro p q h
      exact Subtype.ext (Classical.byContradiction fun hne => hu p.val q.val hne
        (p.property.trans q.property.symm) h)
    let a := c (n+1) (Fin.last n)
    let t := b (n+1) (Fin.last n)
    let M (s : ℤ) := (Critical.form (n+1) v).map RatFunc.C +
      C ((a : RatFunc ℂ) * RatFunc.X + (t : RatFunc ℂ) + (s : RatFunc ℂ))
    have he (l : ℕ) (hl : l ≤ k) (eq : l = n+1) (s : ℤ) :
        (generic (factor hl (c l) (offset (b l) s))).map f = M s := by
      subst l
      exact factor_line f hr hf hf' (c _) (b _) s
    have hq : (fun i : {i // d i = n+1} => (generic (factors d hd c b u i.val)).map f) =
        fun i => M (U i) := funext fun i => he _ (hd i.val).2 i.property _
    apply Eq.mpr (congrArg (fun q => Function.Surjective (blocks q)) hq)
    exact h _ hr' _ v hv a t (hc' _) U hiU

end RPH.Joint
