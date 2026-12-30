module

public import RPH.Threshold
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.RingTheory.Norm.Transitivity

@[expose] public section


/-! Real quadratic generators, minimal polynomials and their norms. -/
noncomputable section
open Polynomial IntermediateField
namespace RPH.Edge

theorem exact_minpoly {F L : Type} [Field F] [Field L] [Algebra F L]
    {x : L} {p : F[X]} (hm : p.Monic) (he : aeval x p = 0)
    (hd : p.natDegree ≤ (minpoly F x).natDegree) : minpoly F x = p := by
  have hi : IsIntegral F x := ⟨p,hm,he⟩
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) hm
    (minpoly.dvd _ _ he) hd).symm

theorem norm_generator {x : ℝ} (hi : IsIntegral ℚ x) :
    Algebra.norm ℚ (AdjoinSimple.gen ℚ x) =
      (-1)^(minpoly ℚ x).natDegree * (minpoly ℚ x).coeff 0 := by
  have hn := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (adjoin.powerBasis hi)
  have hp : minpoly ℚ (AdjoinSimple.gen ℚ x) = minpoly ℚ x :=
    (minpoly.algHom_eq ℚ⟮x⟯.val ℚ⟮x⟯.val.injective (AdjoinSimple.gen ℚ x)).symm
  rw [adjoin.powerBasis_gen,adjoin.powerBasis_dim,hp] at hn
  exact hn

def quadratic (R : Type) [CommRing R] (p q : ℤ) : R[X] :=
  X^2 + (-(C (p:R)*X) + C (q:R))

theorem quadratic_shape (R : Type) [CommRing R] [Nontrivial R] (p q : ℤ) :
    (quadratic R p q).Monic ∧ (quadratic R p q).natDegree = 2 := by
  have h : (-(C (p:R)*X) + C (q:R)).natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le
    · rw [natDegree_neg]; exact natDegree_C_mul_le _ _ |>.trans (by simp)
    · simp
  unfold quadratic
  refine ⟨monic_X_pow_add ?_,?_⟩
  · apply degree_lt_degree (show _ < (X^2 : R[X]).natDegree by rw [natDegree_X_pow]; omega)
      |>.trans_eq (degree_X_pow _)
  · rw [natDegree_add_eq_left_of_natDegree_lt,natDegree_X_pow]
    rw [natDegree_X_pow]; omega

theorem quadratic_data {x : ℝ} (p q : ℤ) (hx : Irrational x)
    (he : x^2 - (p:ℝ)*x + (q:ℝ) = 0) :
    IsIntegral ℤ x ∧ minpoly ℚ x = quadratic ℚ p q ∧ (minpoly ℚ x).natDegree = 2 ∧
      Algebra.norm ℚ (AdjoinSimple.gen ℚ x) = (q:ℚ) := by
  have hi : IsIntegral ℤ x := by
    refine ⟨_,(quadratic_shape ℤ p q).1,show aeval x (quadratic ℤ p q) = 0 from ?_⟩
    simpa only [quadratic,map_add,map_pow,map_neg,map_mul,aeval_X,aeval_C,map_intCast,sub_eq_add_neg,add_assoc] using he
  have hi' : IsIntegral ℚ x := hi.tower_top
  have hp : minpoly ℚ x = quadratic ℚ p q := by
    apply exact_minpoly (quadratic_shape ℚ p q).1
    · simpa only [quadratic,map_add,map_pow,map_neg,map_mul,aeval_X,aeval_C,map_intCast,sub_eq_add_neg,add_assoc] using he
    rw [(quadratic_shape ℚ p q).2,minpoly.two_le_natDegree_iff hi']
    rintro ⟨r,hr⟩
    exact hx.ne_rat r (by simpa using hr.symm)
  have hd : (minpoly ℚ x).natDegree = 2 := hp ▸ (quadratic_shape ℚ p q).2
  refine ⟨hi,hp,hd,?_⟩
  rw [norm_generator hi',hd,hp]
  norm_num [quadratic,coeff_X_pow]

theorem sqrt_three_data :
    IsIntegral ℤ (1+Real.sqrt 3) ∧
    minpoly ℚ (1+Real.sqrt 3) = quadratic ℚ 2 (-2) ∧
    (minpoly ℚ (1+Real.sqrt 3)).natDegree = 2 ∧
    Algebra.norm ℚ (AdjoinSimple.gen ℚ (1+Real.sqrt 3)) = -2 := by
  have hi : Irrational (Real.sqrt 3) := by
    simpa using (irrational_sqrt_natCast_iff (n := 3)).mpr (Nat.prime_three.prime.not_isSquare)
  have hh : Irrational (1+Real.sqrt 3) := by simpa using hi.natCast_add 1
  simpa only [Int.cast_neg,Int.cast_ofNat] using quadratic_data 2 (-2) hh
    (by push_cast; nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)])

theorem golden_data :
    IsIntegral ℤ Real.goldenRatio ∧
    minpoly ℚ Real.goldenRatio = quadratic ℚ 1 (-1) ∧
    (minpoly ℚ Real.goldenRatio).natDegree = 2 ∧
    Algebra.norm ℚ (AdjoinSimple.gen ℚ Real.goldenRatio) = -1 := by
  simpa only [Int.cast_neg,Int.cast_one] using quadratic_data 1 (-1)
    Real.goldenRatio_irrational (by push_cast; linarith [Real.goldenRatio_sq])

end RPH.Edge
