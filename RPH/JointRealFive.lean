module

public import RPH.JointReal

@[expose] public section


/-! Identification with the explicit split quintic. -/
noncomputable section
open Polynomial RPH.Groups
namespace RPH.Joint

theorem splitCoeff_five : splitCoeff 5 = splitFive := by
  have hs : monicFamily (splitCoeff 5) = monicFamily splitFive := by
    have h := splitCoeff_prod 5 (1 : ℤ)
    simp only [Int.cast_id,one_pow,mul_one] at h
    rw [h]
    norm_num [monicFamily,splitFive,Fin.sum_univ_succ,Fin.prod_univ_succ]
    ring
  funext i
  rw [← coeff_family (splitCoeff 5) i,hs,coeff_family]

theorem splitFive_prod {R : Type} [CommRing R] (q : R) :
    monicFamily (fun i : Fin 5 => (splitFive i:R)*q^(i.val+1)) =
      ∏ i : Fin 5, (X - C (((i.val:R)+1)*q)) := by
  rw [← splitCoeff_five,splitCoeff_prod]

theorem splitFive_rational (m : ℕ) :
    (monicFamily (fun i : Fin 5 => (splitFive i:ℚ)*(((3:ℚ)/2)^m)^(i.val+1))).Splits := by
  rw [splitFive_prod]
  exact Splits.prod fun _ _ => Splits.X_sub_C _

end RPH.Joint
