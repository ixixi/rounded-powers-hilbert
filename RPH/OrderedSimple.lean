module

public import RPH.OrderedVieta

@[expose] public section


/-! The moving parameter at the generic tuple is an ordinary
value, including for the pencil with fixed constant coefficient. -/
noncomputable section
open Polynomial Finset
namespace RPH.Ordered
open Groups Critical
variable {s n : ℕ} {A : Type} [Field A] [CharZero A] [Algebra A ℂ]

theorem sep_at (v : Fin s → ℂ) (hi : AlgebraicIndependent A v)
    (a : Fin (n+1) → Params s A) (u : Fin s → A)
    (hz : (MvPolynomial.eval u) ∘ a ∘ Fin.castSucc = 0)
    (hc : MvPolynomial.eval u (a (Fin.last n)) ≠ 0) :
    (monicFamily ((MvPolynomial.aeval v) ∘ a)).Separable := by
  let P := monicFamily a
  have hP := (Joint.shape (Nat.succ_pos n) a).2
  have hd : 1 ≤ P.natDegree := by rw [show P.natDegree = _ from hP]; omega
  let c := MvPolynomial.eval u (a (Fin.last n))
  have h : P.map (MvPolynomial.eval u) = X^(n+1) - C (-c) := by
    unfold P
    rw [monic_map,split_constant]
    rw [show (fun i => MvPolynomial.eval u (a i)) ∘ Fin.castSucc = 0 from hz]
    simp [form,Critical.tail,c]
  have hne : certificate P ≠ 0 := by
    intro h₀
    apply (certificate_test P (MvPolynomial.eval u) hd).mpr _ (by rw [h₀,map_zero])
    rw [h,show P.natDegree = _ from hP,natDegree_X_pow_sub_C]
    exact ⟨rfl,separable_X_pow_sub_C _ (Nat.cast_ne_zero.mpr n.succ_ne_zero) (neg_ne_zero.mpr hc)⟩
  have hm := ((certificate_test P (MvPolynomial.aeval (R := A) v).toRingHom hd).mp
    ((map_ne_zero_iff _ (algebraicIndependent_iff_injective_aeval.mp hi)).mpr hne)).2
  rw [show P = monicFamily a from rfl,monic_map] at hm
  exact hm

theorem sep_ordinary (v : Fin (n+1) → ℂ) (hi : AlgebraicIndependent A v) :
    (monicFamily v).Separable := by
  have hh := sep_at (n := n) v hi MvPolynomial.X (Fin.snoc (0 : Fin n → A) 1)
    (by ext; simp) (by simp)
  simpa [Function.comp_def] using hh

theorem sep_product (v : Fin n → ℂ) (hi : AlgebraicIndependent A v) (c : A) (hc : c ≠ 0) :
    (monicFamily (Fin.snoc v (algebraMap A ℂ c))).Separable := by
  let a : Fin (n+1) → Params n A := Fin.snoc MvPolynomial.X (MvPolynomial.C c)
  have hh := sep_at v hi a 0 (by ext; simp [a]) (by simpa [a] using hc)
  have he : MvPolynomial.aeval v ∘ a = Fin.snoc v (algebraMap A ℂ c) := by
    funext i
    cases i using Fin.lastCases <;> simp [a]
  rwa [he] at hh

omit [CharZero A] in
theorem unmarked (v : Fin (n+1) → ℂ) (hi : AlgebraicIndependent A v) (c : A) (hc : c ≠ 0) :
    (monicFamily v).eval (algebraMap A ℂ c) ≠ 0 := by
  let p : Family (n+1) A := monicFamily MvPolynomial.X
  have he {F : Type} [Field F] (φ : Params (n+1) A →+* F) :
      φ (p.eval (MvPolynomial.C c)) =
        (monicFamily (φ ∘ MvPolynomial.X)).eval (φ (MvPolynomial.C c)) := by
    rw [← eval_map_apply]
    unfold p
    rw [monic_map]
    rfl
  have h : p.eval (MvPolynomial.C c) ≠ 0 := by
    intro h
    have hh := he (MvPolynomial.eval 0)
    rw [h,map_zero] at hh
    simp [monicFamily] at hh
    exact pow_ne_zero _ hc hh.symm
  have hh := (map_ne_zero_iff _ (algebraicIndependent_iff_injective_aeval.mp hi)).mpr h
  change (MvPolynomial.aeval (R := A) v).toRingHom (p.eval (MvPolynomial.C c)) ≠ 0 at hh
  rw [he] at hh
  simpa [Function.comp_def] using hh
end RPH.Ordered
