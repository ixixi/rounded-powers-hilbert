module

public import RPH.FreeClosureAction

@[expose] public section


/-! Dominance on the fixed loci for reciprocal pairs. -/
noncomputable section
open scoped Classical
open Finset Polynomial
namespace RPH.FreeClosure
open Coordinate Newton Dominance

variable {s d N : ℕ}

theorem known_last (v : Fin (s+1) → F s) {i : Fin (s+1)}
    (h : v i ∈ coeffs s v) : IsAlgebraic (coeffs s v) (E v (s+1)) := by
  let T := coeffs s v
  have hv := vieta v
  rw [Fintype.card_fin,Groups.monicFamily,Fin.sum_univ_castSucc] at hv
  have hz := congrArg (eval (-v i)) hv
  rw [eval_add,eval_add,eval_prod,prod_eq_zero (mem_univ i) (by simp)] at hz
  simp only [Fin.val_last,first,Nat.sub_self,pow_zero,mul_one,eval_C,← add_assoc] at hz
  rw [eq_neg_of_add_eq_zero_right hz]
  suffices ∀ z : F s, z ∈ T → IsAlgebraic T z by
    apply this
    rw [eval_pow,eval_X,eval_finsetSum]
    apply T.neg_mem
    refine T.add_mem (pow_mem (T.neg_mem h) (s+1)) ?_
    apply T.sum_mem
    intro j _
    rw [eval_mul,eval_C,eval_pow,eval_X]
    exact T.mul_mem (IntermediateField.subset_adjoin _ _ ⟨j,rfl⟩) (pow_mem (T.neg_mem h) (s+1-(j.val+1)))
  exact fun z hz => isAlgebraic_algebraMap (⟨z,hz⟩ : T)

def side {R : Type} [CommRing R] (N : ℕ) (v : Rˣ) : R :=
  ↑(v ^ N) + ↑((v ^ N)⁻¹)

@[simp] theorem side_map {R L : Type} [CommRing R] [Algebra ℂ R] [CommRing L] [Algebra ℂ L]
    (f : R →ₐ[ℂ] L) (N : ℕ) (v : Rˣ) : f (side N v) = side N (push f v) := by
  simp only [side,map_add,← push_val f,map_inv,map_pow]

theorem side_indep (hd : d ≤ s) (hn : 0 < N) (i : Fin (s+1))
    (y : Fin (s+1) → (F s)ˣ) (hy : ∀ k, (y (i.succAbove k) : F s) = coord k)
    (hs : IsAlgebraic (coeffs s (side N ∘ y)) (E (side N ∘ y) (s+1))) :
    AlgebraicIndependent ℂ (topE d (side N ∘ y)) := by
  let w := side N ∘ y
  let T := coeffs s w
  let L := (algebraicClosure T (F s)).restrictScalars ℂ
  refine first_independent w ?_ hd
  intro k
  have hw : IsAlgebraic L (w (i.succAbove k)) := by
    apply algebraic
    intro j
    by_cases hj : j.val < s
    · exact (algebraicClosure T (F s)).algebraMap_mem
        (⟨E w (j.val+1),IntermediateField.subset_adjoin _ _ ⟨⟨j.val,hj⟩,rfl⟩⟩ : T)
    have hc : j.val < s+1 := j.isLt.trans_le (Fintype.card_fin _).le
    rw [show j.val+1 = s+1 by omega]
    exact mem_algebraicClosure_iff.mpr hs
  change IsAlgebraic (algebraicClosure T (F s)) (side N (y (i.succAbove k))) at hw
  rw [side,Units.val_inv_eq_inv_val,Units.val_pow_eq_pow_val,hy] at hw
  exact (IsIntegral.of_pow hn (pair_root _ (pow_ne_zero _ (coord_ne k))
    (hw.restrictScalars T)).isIntegral).isAlgebraic

def yc (i : Fin s) : (F s)ˣ := Units.mk0 (coord i) (coord_ne i)

theorem side_zero (hd : d ≤ s) (hn : 0 < N) (i : Fin (s+1)) (a : ℂˣ) :
    ∃ y : Fin (s+1) → (F s)ˣ, y i = cunit _ a ∧
      AlgebraicIndependent ℂ (topE d (side N ∘ y)) := by
  let y : Fin (s+1) → (F s)ˣ := Fin.insertNth i (cunit _ a) (@yc s)
  have hy : y i = cunit _ a := Fin.insertNth_apply_same ..
  refine ⟨y,hy,side_indep hd hn i y ?_ (known_last _ (i := i) ?_)⟩
  · intro k
    simp [y,yc]
  · rw [Function.comp_apply,hy,side,← map_pow,← map_inv,cunit_val,cunit_val]
    exact add_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.algebraMap_mem _ _)

theorem side_collision (hd : d ≤ s) (hn : 0 < N) (i j : Fin (s+1)) (hij : i ≠ j) :
    ∃ y : Fin (s+1) → (F s)ˣ, y i = y j ∧
      AlgebraicIndependent ℂ (topE d (side N ∘ y)) := by
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hij.symm
  let y : Fin (s+1) → (F s)ˣ := Fin.insertNth i (yc l) (@yc s)
  have hy : y i = y (i.succAbove l) := by simp [y]
  refine ⟨y,hy,side_indep hd hn i y ?_ (last_of_collision _ hij (congrArg (side N) hy))⟩
  intro k
  simp [y,yc]
end RPH.FreeClosure
