module

public import RPH.CriticalPrefix
public import RPH.CriticalFreeProd
public import RPH.CriticalPair

@[expose] public section


/-! Choosing the remaining fixed coefficients over a geometric generic prefix. -/
noncomputable section
open Polynomial
namespace RPH.Critical

variable {A K : Type} [Field A] [CharZero A] [Field K] [CharZero K] [IsAlgClosed K]
variable [Algebra A K] {p d : ℕ}

omit [CharZero A] in
theorem free_ext (hd : 2 ≤ d) (v : Fin (d-1) → K) :
    MvPolynomial.aeval v (freePoly A d) ≠ 0 ↔ Free (form d v) := by
  change (MvPolynomial.aeval v).toRingHom (freePoly A d) ≠ 0 ↔ _
  rw [freePoly,freeGuard_map,form_map]
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,MvPolynomial.aeval_X]
  exact freeGuard_test hd (form_degree hd _)

omit [CharZero A] in
theorem prod_ext (hd : 2 ≤ d) (c : A) (v : Fin (d-2) → K) :
    MvPolynomial.aeval v (prodPoly d c) ≠ 0 ↔
      let G := prodForm d (algebraMap A K c) v
      Simple (numer G) (-G.derivative) := by
  change (MvPolynomial.aeval v).toRingHom (prodPoly d c) ≠ 0 ↔ _
  rw [prodPoly,prodGuard_map,prodForm_map]
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,MvPolynomial.aeval_X,
    MvPolynomial.aeval_C]
  have hh := prodForm_shape hd (algebraMap A K c) v
  exact prodGuard_test hd hh.1 hh.2

theorem choose_free (hd : 2 ≤ d) (h : p ≤ d-1) (u : Fin p → K) (hi : AlgebraicIndependent A u) :
    ∃ v : Fin (d-1) → K, v ∘ Fin.castLE h = u ∧ Free (form d v) := by
  have hn : freePoly A d ≠ 0 := by
    intro he
    have ht := free_ext (A := A) hd (single d (1:K))
    rw [Free,form_zero hd,single_form hd] at ht
    exact ht.mpr (trin_good hd one_ne_zero) (by rw [he,map_zero])
  obtain ⟨v,hv,he⟩ := choose_suffix h u hi hn
  exact ⟨v,hv,(free_ext hd v).mp he⟩

theorem choose_product (hd : 2 ≤ d) (h : p ≤ d-2) {c : A} (hc : c ≠ 0)
    (u : Fin p → K) (hi : AlgebraicIndependent A u) :
    ∃ v : Fin (d-2) → K, v ∘ Fin.castLE h = u ∧ Product d (prodForm d (algebraMap A K c) v) := by
  have hc' : algebraMap A K c ≠ 0 := (map_ne_zero_iff _ (algebraMap A K).injective).mpr hc
  have hn : prodPoly d c ≠ 0 := by
    intro he
    have ht := prod_ext (K := K) hd c 0
    dsimp only at ht
    rw [prod_special] at ht
    exact ht.mpr (prod_good hd hc') (by rw [he,map_zero])
  obtain ⟨v,hv,he⟩ := choose_suffix h u hi hn
  have hh := prodForm_shape hd (algebraMap A K c) v
  exact ⟨v,hv,prod_result hd hh.1 hh.2 (by rwa [prodForm_zero hd]) ((prod_ext hd c v).mp he)⟩

theorem choose_pair (hd : 2 ≤ d) (h : p ≤ d-1) (u : Fin p → K) (hi : AlgebraicIndependent A u) :
    ∃ v : Fin (d-1) → K, v ∘ Fin.castLE h = u ∧ Pair (form d v) := by
  obtain ⟨v,hv,he⟩ := choose_suffix h u
    (hi.restrictScalars (algebraMap ℚ A).injective) (pairPoly_ne hd)
  exact ⟨v,hv,(pairPoly_test hd v).mp he⟩

end RPH.Critical
