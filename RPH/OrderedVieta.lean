module

public import RPH.OrderedConstant
public import RPH.CriticalChoice
public import RPH.JointModel

@[expose] public section


/-! On each line the omitted coefficients are precisely the terms of
degrees zero, or zero and one. The signs below use the roots -wᵢ. -/
noncomputable section
open Polynomial Finset
open scoped Classical unitInterval
namespace RPH.Ordered
open FreeClosure Groups Critical
variable {s d : ℕ} {K J : Type} [Field K] [Algebra ℂ K] [Fintype J]

theorem vieta (e : K ≃+* ℂ) (w : J → K) (h : Fintype.card J = s) :
    monicFamily (e ∘ topE s w) = ∏ i, (X - C (-e (w i))) := by
  subst s
  have h : Groups.monicFamily (fun i : Fin (Fintype.card J) =>
      MvPolynomial.esymm J ℂ (i.val+1)) =
      ∏ i : J, (X + C (MvPolynomial.X i)) := by
    rw [MvPolynomial.prod_C_add_X_eq_sum_esymm,Finset.sum_range_succ',
      ← Fin.sum_univ_eq_sum_range, add_comm]
    simp [Groups.monicFamily,MvPolynomial.esymm_zero]
  have H := congrArg (Polynomial.map (MvPolynomial.aeval (R := ℂ) w).toRingHom) h
  simp only [Groups.monic_map,Polynomial.map_prod, Polynomial.map_add,Polynomial.map_C,
    Polynomial.map_X,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,MvPolynomial.aeval_X] at H
  have hK : monicFamily (topE (Fintype.card J) w) = ∏ i, (X + C (w i)) := H
  have E := congrArg (Polynomial.map e.toRingHom) hK
  simp only [monic_map,Polynomial.map_prod, Polynomial.map_add, Polynomial.map_C,
    Polynomial.map_X] at E
  simp only [map_neg, sub_neg_eq_add]
  exact E

theorem split_constant {R : Type} [CommRing R] (v : Fin (s+1) → R) :
    monicFamily v = form (s+1) (v ∘ Fin.castSucc) - C (-v (Fin.last s)) := by
  rw [monicFamily, Fin.sum_univ_castSucc, form, Critical.tail]
  simp [add_assoc]

theorem split_linear {R : Type} [CommRing R] (v : Fin (s+2) → R) :
    monicFamily v = prodForm (s+2) (v (Fin.last (s+1))) (v ∘ Fin.castSucc ∘ Fin.castSucc) +
      C (v (Fin.last s).castSucc) * X := by
  rw [monicFamily, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, prodForm, Critical.tail]
  simp [add_left_comm,add_comm]
  rfl

theorem ordinary_prefix (e : K ≃+* ℂ) (w : J → K) (h : Fintype.card J = s+1)
    (v : Fin s → ℂ) (t : ℂ)
    (he : ∏ i, (X - C (-e (w i))) = form (s+1) v - C t) :
    e ∘ topE s w = v := by
  have H : monicFamily (e ∘ topE (s+1) w) = monicFamily (Fin.snoc v (-t)) := by
    rw [vieta e w h,he,split_constant]
    simp [Function.comp_def]
  funext i
  simpa only [Joint.coeff_family,Fin.snoc_castSucc] using!
    congrArg (fun P : ℂ[X] => P.coeff (s+1-(i.castSucc.val+1))) H

theorem product_prefix (e : K ≃+* ℂ) (w : J → K) (h : Fintype.card J = s+2)
    (v : Fin s → ℂ) (t c : ℂ)
    (he : ∏ i, (X - C (-e (w i))) = prodForm (s+2) c v + C t * X) :
    e ∘ topE s w = v := by
  have H : monicFamily (e ∘ topE (s+2) w) = monicFamily (Fin.snoc (Fin.snoc v t) c) := by
    rw [vieta e w h,he,split_linear]
    simp [Function.comp_def]
  funext i
  simpa only [Joint.coeff_family,Fin.snoc_castSucc] using!
    congrArg (fun P : ℂ[X] => P.coeff (s+2-(i.castSucc.castSucc.val+1))) H

end RPH.Ordered
