module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.Ideal.UFD
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.Squarefree.Basic

@[expose] public section


/-! Minimal relations and the height of a prime detected by one partial derivative. -/
noncomputable section
namespace RPH.SimplePrime
open scoped Classical nonZeroDivisors
open MvPolynomial

variable {ι E : Type} [Field E]

theorem degree_drop {F : MvPolynomial ι E} {j : ι} (h : pderiv j F ≠ 0) :
    (pderiv j F).totalDegree < F.totalDegree := by
  have h0 : F.totalDegree ≠ 0 := by
    intro e
    exact h (by rw [totalDegree_eq_zero_iff_eq_C.mp e,pderiv_C])
  suffices (pderiv j F).totalDegree ≤ F.totalDegree - 1 by omega
  apply Finset.sup_le
  intro m hm
  rw [mem_support_iff,coeff_pderiv] at hm
  have hd := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hm))
  rw [Finsupp.sum_add_index (by intros; rfl) (by intros; rfl),
    Finsupp.sum_single_index (by rfl)] at hd
  exact Nat.le_sub_one_of_lt hd

theorem nonconstant_partial [CharZero E] {F : MvPolynomial ι E} (h : F ≠ C (F.coeff 0)) :
    ∃ j, pderiv j F ≠ 0 := by
  by_contra! h0
  apply h
  ext m
  by_cases hm : m = 0
  · simp [hm]
  rw [coeff_C,ite_eq_right (Ne.symm hm)]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (show (⇑m) ≠ ⇑(0 : ι →₀ ℕ) from
    fun e => hm (Finsupp.ext (congrFun e)))
  have hle : Finsupp.single j 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hj)
  have e := coeff_pderiv (i := j) F (m - Finsupp.single j 1)
  rw [h0,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,tsub_add_cancel_of_le hle] at e
  exact (mul_eq_zero.mp e.symm).resolve_right (by rw [← Nat.cast_add_one]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))

theorem minimal_partial [CharZero E] (P : MvPolynomial ι E → Prop)
    (hC : ∀ x, P (C x) → x = 0)
    (hex : ∃ F, F ≠ 0 ∧ P F) :
    ∃ F, P F ∧ ∃ j, ¬ P (pderiv j F) := by
  obtain ⟨F,⟨hF,hP⟩,hmin⟩ := (measure (totalDegree (R := E) (σ := ι))).wf.has_min
    {F | F ≠ 0 ∧ P F} (by simpa [Set.Nonempty] using hex)
  have hn : F ≠ C (F.coeff 0) := by
    intro e
    exact hF (e.trans (by rw [hC (F.coeff 0) ((congrArg P e).mp hP),map_zero]))
  obtain ⟨j,hj⟩ := nonconstant_partial hn
  exact ⟨F,hP,j,fun h => hmin _ ⟨hj,h⟩ (degree_drop hj)⟩

attribute [local instance] Polynomial.algebra Polynomial.isLocalization in
theorem height_bound {A : Type} [CommRing A] [IsDomain A] (I : Ideal (Polynomial A))
    [I.IsPrime] (hc : ∀ x, Polynomial.C x ∈ I → x = 0) : I.height ≤ 1 := by
  let M := (nonZeroDivisors A).map Polynomial.C
  have hd : Disjoint (M : Set (Polynomial A)) (I : Set (Polynomial A)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ h
    exact mem_nonZeroDivisors_iff_ne_zero.mp hx (hc x h)
  let S := Polynomial (FractionRing A)
  have hI := IsLocalization.isPrime_of_isPrime_disjoint M S I inferInstance hd
  have h := Ideal.height_le_ringKrullDim_of_isPrime (I := I.map (algebraMap _ S))
  rw [IsLocalization.height_map_of_disjoint M _ hd] at h
  apply WithBot.coe_le_coe.mp
  exact h.trans (show ringKrullDim S ≤ (1 : WithBot ℕ∞) from by
    simpa using (Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 1 S)))

theorem principal [Finite ι] (I : Ideal (MvPolynomial ι E)) [I.IsPrime] (hne : I ≠ ⊥)
    (j : ι) (h : ∀ F ∈ I, pderiv j F = 0 → F = 0) : I.IsPrincipal := by
  let A := MvPolynomial {x : ι // x ≠ j} E
  let e : Polynomial A ≃ₐ[E] MvPolynomial ι E :=
    (optionEquivLeft E _).symm.trans (renameEquiv E (Equiv.optionSubtypeNe j))
  have hd (x : A) : pderiv j (e (Polynomial.C x)) = 0 := by
    change MvPolynomial {x : ι // x ≠ j} E at x
    induction x using MvPolynomial.induction_on with
    | C x => rw [show e (Polynomial.C (C x)) = C x from e.commutes x,pderiv_C]
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy,add_zero]
    | mul_X x i hx =>
      have hh : e (Polynomial.C (X i)) = X i.val := by
        dsimp only [e]
        rw [AlgEquiv.trans_apply,optionEquivLeft_symm_C_X,renameEquiv_apply,rename_X]
        rfl
      rw [map_mul,map_mul,pderiv_mul,hx,hh,pderiv_X_of_ne i.property,zero_mul,mul_zero,zero_add]
  have ht := height_bound (I.comap e.toRingEquiv)
    (fun x hx => Polynomial.C_injective (e.injective ((h _ hx (hd x)).trans (by simp))))
  rw [RingEquiv.height_comap] at ht
  apply UniqueFactorizationMonoid.isPrincipal_of_height_eq_one
  exact le_antisymm ht (Order.one_le_iff_ne_zero.mpr (mt Ideal.height_eq_zero_iff_eq_bot.mp hne))

end RPH.SimplePrime
