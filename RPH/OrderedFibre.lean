module

public import RPH.OrderedGuard
public import RPH.OrderedTrace

@[expose] public section


/-! On the starting fibre the labelled generic roots give a bijection.
Conversely any labelling of a regular fibre gives the exact factorization. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace RPH.Ordered
open Groups RationalCover Critical
variable {s d : ℕ} {J : Type} [Fintype J] {p q : ℂ[X]} {V : Finset ℂ} {t : Base V}

theorem start (h : Regular p q V d) (hc : Fintype.card J = d)
    (x : J → ℂ) (P : ℂ[X]) (hp : P = ∏ i, (X - C (x i))) (hs : P.Separable)
    (he : ∀ z, P.eval z = 0 → (p - C t.val * q).eval z = 0) :
    ∃ e : J ≃ Fiber p q V t, values e = x := by
  have hx : Function.Injective x := separable_prod_X_sub_C_iff.mp (hp ▸ hs)
  have hz (i : J) : (p - C t.val * q).eval (x i) = 0 := by
    apply he
    rw [hp,eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp)
  let f (i : J) := mkFiber t (x i) (h.den t _ (hz i)) ((eval_zero_iff
    (h.den t _ (hz i))).mp (hz i))
  have hi : Function.Injective f := fun _ _ hh => hx (congrArg (fun a => a.val.val) hh)
  have : Finite (Fiber p q V t) := h.finite t
  exact ⟨Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr
    ⟨hi, by rw [Nat.card_eq_fintype_card,h.card,hc]⟩),rfl⟩

theorem finish (e : J ≃ Fiber p q V t) (hc : Fintype.card J = d)
    (P : ℂ[X]) (hm : P.Monic) (hd : P.natDegree = d)
    (he : ∀ z, (p - C t.val * q).eval z = 0 → P.eval z = 0) :
    ∏ i, (X - C (values e i)) = P := by
  have hi : Function.Injective (values e) := fun _ _ hh => e.injective (fiber_ext hh)
  symm
  apply eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _) hm
  · exact Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hi)
      (fun i => dvd_iff_isRoot.mpr (he _ (fiber_root t (e i))))
  rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp [hd,hc]

theorem finish_poly (v : Fin s → ℂ) {V : Finset ℂ} {t : Base V}
    (e : J ≃ Fiber (form (s+1) v) 1 V t) (hc : Fintype.card J = s+1) :
    ∏ i, (X - C (values e i)) = form (s+1) v - C t.val := by
  have hh := Joint.shape (Nat.succ_pos s) (Fin.snoc v (-t.val))
  rw [split_constant] at hh
  simp only [Function.comp_def, Fin.snoc_castSucc, Fin.snoc_last, neg_neg] at hh
  exact finish e hc _ hh.1 hh.2 (by simp)

theorem finish_prod (v : Fin s → ℂ) (c : ℂ) {V : Finset ℂ} {t : Base V}
    (e : J ≃ Fiber (-prodForm (s+2) c v) X V t) (hc : Fintype.card J = s+2) :
    ∏ i, (X - C (values e i)) = prodForm (s+2) c v + C t.val * X := by
  have hh := Joint.shape (Nat.succ_pos (s+1)) (Fin.snoc (Fin.snoc v t.val) c)
  rw [split_linear] at hh
  simp only [Function.comp_def, Fin.snoc_castSucc, Fin.snoc_last] at hh
  exact finish e hc _ hh.1 hh.2 (by intro z; rw [← neg_add',eval_neg,neg_eq_zero]; exact id)

end RPH.Ordered
