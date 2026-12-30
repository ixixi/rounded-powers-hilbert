module

public import RPH.JointModel

@[expose] public section


/-! The signed elementary symmetric coefficients and the real root model. -/
noncomputable section
open Polynomial RPH.Groups
namespace RPH.Joint

variable {d : ℕ}

/-- The index `i` corresponds to the term of weight `i.val + 1`. -/
def splitCoeff (d : ℕ) (i : Fin d) : ℤ :=
  (-1)^(i.val+1) * MvPolynomial.eval (fun a : Fin d => (a.val:ℤ) + 1)
    (MvPolynomial.esymm (Fin d) ℤ (i.val+1))

theorem splitCoeff_ne (d : ℕ) (i : Fin d) : splitCoeff d i ≠ 0 := by
  apply mul_ne_zero (pow_ne_zero _ (by decide : (-1 : ℤ) ≠ 0))
  simp only [MvPolynomial.esymm,map_sum,map_prod,MvPolynomial.eval_X]
  apply ne_of_gt
  apply Finset.sum_pos (fun s _ => Finset.prod_pos fun a _ => by positivity)
  rw [Finset.powersetCard_nonempty,Finset.card_univ,Fintype.card_fin]
  exact i.isLt

theorem splitCoeff_prod {R : Type} [CommRing R] (d : ℕ) (q : R) :
    monicFamily (fun i : Fin d => (splitCoeff d i : R)*q^(i.val+1)) =
      ∏ i : Fin d, (X - C (((i.val:R)+1)*q)) := by
  let w : Fin d → R := fun a => -(((a.val:R)+1)*q)
  have he (i : Fin d) :
      (splitCoeff d i : R)*q^(i.val+1) = MvPolynomial.eval w
        (MvPolynomial.esymm (Fin d) R (i.val+1)) := by
    simp only [splitCoeff,MvPolynomial.esymm,map_sum,map_prod,MvPolynomial.eval_X,
      Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_sum,Int.cast_prod,
      Int.cast_add,Int.cast_natCast,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s hs
    have hc := (Finset.mem_powersetCard.mp hs).2
    have hw (a : Fin d) : w a = (-1:R) * (((a.val:R)+1)*q) := (neg_one_mul _).symm
    simp only [hw,Finset.prod_mul_distrib,Finset.prod_const,hc,mul_assoc]
  have hv : monicFamily (fun i : Fin d => MvPolynomial.esymm (Fin d) R (i.val+1)) =
      ∏ i : Fin d, (X + C (MvPolynomial.X i)) := by
    rw [MvPolynomial.prod_C_add_X_eq_sum_esymm, Fintype.card_fin,
      Finset.sum_range_succ',← Fin.sum_univ_eq_sum_range,add_comm]
    simp [monicFamily,MvPolynomial.esymm_zero]
  simp_rw [he]
  rw [← monic_map,hv,Polynomial.map_prod]
  simp [w,sub_eq_add_neg]

theorem splitCoeff_real (d : ℕ) : DistinctRealRoots (splitCoeff d) := by
  refine ⟨fun i => (i.val:ℝ) + 1,fun i j h => Fin.ext ?_,fun i => ?_⟩
  · exact_mod_cast add_right_cancel h
  · rw [← eval_map_algebraMap,rationalFamily,monic_map]
    simp only [map_intCast]
    have hh := splitCoeff_prod d (1 : ℝ)
    simp only [one_pow,mul_one] at hh
    rw [hh,eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- A degree-sized injective list already accounts for the whole monic polynomial. -/
theorem real_factorization (v : Fin d → ℤ) (r : Fin d → ℝ) (hi : Function.Injective r)
    (hr : ∀ i, aeval (r i) (rationalFamily v) = 0) :
    (rationalFamily v).map (algebraMap ℚ ℝ) = ∏ i, (X - C (r i)) := by
  by_cases hd : d = 0
  · subst d
    simp [rationalFamily,monicFamily]
  have hs : (rationalFamily v).Monic ∧ (rationalFamily v).natDegree = d :=
    shape (Nat.pos_of_ne_zero hd) _
  apply eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C r _)
    (hs.1.map _)
  · apply Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hi)
    intro i
    rw [dvd_iff_isRoot,IsRoot,eval_map_algebraMap]
    exact hr i
  · rw [hs.1.natDegree_map,hs.2,natDegree_finsetProd_X_sub_C_eq_card,
      Finset.card_univ,Fintype.card_fin]

/-- Separability of the *whole* product makes the real roots distinct across
different factors, including factors of equal degree. -/
theorem real_product {I : Type} [Fintype I] (d : I → ℕ) (v : (i : I) → Fin (d i) → ℤ)
    (hr : ∀ i, DistinctRealRoots (v i))
    (hs : (∏ i, rationalFamily (v i)).Separable) :
    ((∏ i, rationalFamily (v i)).map (algebraMap ℚ ℝ)).Splits ∧
    ∃ r : (Σ i, Fin (d i)) → ℝ, Function.Injective r ∧
      ∀ i a, aeval (r ⟨i,a⟩) (rationalFamily (v i)) = 0 := by
  unfold DistinctRealRoots at hr
  choose w hw hn using hr
  let r : (Σ i, Fin (d i)) → ℝ := fun j => w j.1 j.2
  have he : (∏ i, rationalFamily (v i)).map (algebraMap ℚ ℝ) =
      ∏ j, (X - C (r j)) := by
    rw [Polynomial.map_prod,Fintype.prod_sigma]
    exact Finset.prod_congr rfl fun i _ => real_factorization _ _ (hw i) (hn i)
  rw [← separable_map (algebraMap ℚ ℝ),he] at hs
  rw [he]
  exact ⟨Splits.prod (fun _ _ => Splits.X_sub_C _),r,separable_prod_X_sub_C_iff.mp hs,hn⟩

end RPH.Joint
