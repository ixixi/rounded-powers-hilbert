module

public import RPH.JointHigher
public import RPH.JointInertia

@[expose] public section

/-! One rational point on the diagonal works simultaneously for all the other factors. -/
noncomputable section
open Polynomial Equiv RPH.Groups
open scoped Classical
namespace RPH.Joint

variable {k d : ℕ} {I : Type} [Fintype I]

theorem diagonal_point (a b : Fin k) (P : I → Family k ℚ) (hm : ∀ i, (P i).Monic)
    (hp : ∀ i, 1 ≤ (P i).natDegree) (h : ∀ i, Good a b (P i)) :
    ∃ x : Fin k → ℚ, x a = x b ∧ ∀ i, ((P i).map (MvPolynomial.eval x)).Separable := by
  let r : Fin k → Fin k := fun t => if t = b then a else t
  let D := MvPolynomial.rename r (∏ i, certificate (P i))
  have ne : D ≠ 0 := by
    rw [show D = ∏ i, MvPolynomial.rename r (certificate (P i)) from
      map_prod _ _ _,Finset.prod_ne_zero_iff]
    intro i _
    obtain ⟨K,_,_,x,hx,hs⟩ := h i
    have eq : x ∘ r = x := by
      funext l
      by_cases hl : l = b <;> simp [r,hl,hx]
    have hne := (certificate_test _ (MvPolynomial.aeval x).toRingHom (hp i)).mpr
      ⟨(hm i).natDegree_map _,hs⟩
    intro he
    have eh := congrArg (MvPolynomial.aeval x) he
    rw [MvPolynomial.aeval_rename,eq,map_zero] at eh
    exact hne eh
  obtain ⟨y,hy⟩ : ∃ y : Fin k → ℚ, MvPolynomial.eval y D ≠ 0 := by
    by_contra! he
    exact ne (MvPolynomial.funext (fun y => by rw [map_zero,he]))
  refine ⟨y ∘ r,by simp [r],fun i => ?_⟩
  unfold D at hy
  rw [MvPolynomial.eval_rename,map_prod,Finset.prod_ne_zero_iff] at hy
  exact ((certificate_test _ (MvPolynomial.eval (y ∘ r)) (hp i)).mp
    (hy i (Finset.mem_univ i))).2

abbrev Coeff := (n : ℕ) → Fin n → ℤ

def Distinct {I : Type} (d : I → ℕ) (u : I → ℤ) : Prop :=
  ∀ i j, i ≠ j → d i = d j → u i ≠ u j

def factors {I : Type} (d : I → ℕ) (hd : ∀ i, 2 ≤ d i ∧ d i ≤ k)
    (c b : Coeff) (u : I → ℤ) (i : I) : Family k ℚ :=
  factor (hd i).2 (c (d i)) (offset (b (d i)) (u i))

omit [Fintype I] in
theorem other_good (d : I → ℕ) (hd : ∀ i, 2 ≤ d i ∧ d i ≤ k)
    (c b : Coeff) (u : I → ℤ) (hc : ∀ i a, c (d i) a ≠ 0) (hu : Distinct d u)
    (l p : I) (hl : l ≠ p) (i j : Fin (d l)) (hij : i ≠ j) :
    Good (i.castLE (hd l).2) (j.castLE (hd l).2) ((factors d hd c b u p).map
      (model (hd l).2 (c (d l)) (offset (b (d l)) (u l))).toRingHom) := by
  have h1 (t) : 0 < d t := by have := (hd t).1; omega
  unfold factors
  rcases lt_trichotomy (d p) (d l) with h|h|h
  · exact lower_good _ _ (h1 p) h _ _ (hc l) _ _ (hc p) _ _ hij
  · have hv := hu l p hl h.symm
    have aux (n) (hn : n ≤ k) (eq : n = d l) :
        Good (i.castLE (hd l).2) (j.castLE (hd l).2)
          ((factor hn (c n) (offset (b n) (u p))).map
            (model (hd l).2 (c (d l)) (offset (b (d l)) (u l))).toRingHom) := by
      subst n
      exact same_good _ (h1 l) _ _ (hc l) _ _ hv i j
    exact aux _ _ h
  · exact higher_good _ _ h _ _ _ _ (hc p) i j

theorem model_inertia (hd : d ≤ k) (i j : Fin d)
    (P : I → Family k ℚ) (hm : ∀ l, (P l).Monic)
    (hp : ∀ l, 1 ≤ (P l).natDegree) (hs : ∀ l, (generic (P l)).Separable)
    (h : ∀ l, Good (i.castLE hd) (j.castLE hd) (P l))
    (hf : ∀ l, (P l).map (flip hd i j).toRingHom = P l) :
    ∃ σ : AlgebraicClosure (Functions k ℚ) ≃+* AlgebraicClosure (Functions k ℚ),
      (∀ a, σ (algebraMap (Params k ℚ) (AlgebraicClosure (Functions k ℚ)) a) =
        algebraMap _ _ (flip hd i j a)) ∧
      ∀ l, ∀ x : RootSpace (generic (P l)), σ x.val = x.val := by
  obtain ⟨x,hx,hsep⟩ := diagonal_point _ _ P hm hp h
  let : NormalizedGCDMonoid (Params k ℚ) := Classical.arbitrary _
  refine inertia (D := Functions k ℚ) (MvPolynomial.eval x) MvPolynomial.C
    (fun z => MvPolynomial.eval_C z) (flip hd i j) ?_ P hm hs hsep hf
  intro a
  change MvPolynomial.eval x (MvPolynomial.rename (swap _ _) a) = _
  rw [MvPolynomial.eval_rename,show x ∘ swap (i.castLE hd) (j.castLE hd) = x from
    _root_.funext (apply_swap_eq_self hx)]

end RPH.Joint
