module

public import RPH.FreeClosureBase

@[expose] public section


/-! Dominance on a coordinate hyperplane and on a diagonal. A collision
determines the omitted constant term algebraically, by differentiation. -/
noncomputable section
open scoped Classical
open Polynomial Finset
namespace RPH.FreeClosure
open Coordinate Newton StandardSums Dominance

variable {s d N : ℕ}

theorem double_root {K : Type} [Field K] {ι : Type} [Fintype ι] {i j : ι}
    (v : ι → K) (hij : i ≠ j) (h : v i = v j) :
    eval (-v i) (derivative (∏ k, (X + C (v k)))) = 0 := by
  rw [derivative_prod_finset,eval_finsetSum]
  apply sum_eq_zero
  intro k _
  rw [eval_mul,eval_prod]
  suffices ∏ a ∈ univ.erase k, eval (-v i) (X + C (v a)) = 0 by rw [this,zero_mul]
  by_cases hk : k = i
  · subst k
    exact prod_eq_zero (mem_erase.mpr ⟨hij.symm,mem_univ j⟩) (by simp [h])
  · exact prod_eq_zero (mem_erase.mpr ⟨Ne.symm hk,mem_univ i⟩) (by simp)

theorem last_of_collision (v : Fin (s+1) → F s) {i j : Fin (s+1)} (hij : i ≠ j)
    (h : v i = v j) :
    IsAlgebraic (coeffs s v) (E v (s+1)) := by
  let T := coeffs s v
  let a : Fin s → T := fun k => ⟨E v (k.val+1),
    IntermediateField.subset_adjoin _ _ ⟨k,rfl⟩⟩
  let g : Polynomial T := X^(s+1) + ∑ k : Fin s, C (a k) * X^(s+1-(k.val+1))
  have he : g.map (algebraMap T (F s)) + C (E v (s+1)) = ∏ k, (X + C (v k)) := by
    rw [← vieta,Fintype.card_fin,Groups.monicFamily,Fin.sum_univ_castSucc]
    simp [g,Polynomial.map_sum,first,← add_assoc]
    rfl
  have hd := congrArg derivative he
  rw [map_add,derivative_C,add_zero,derivative_map] at hd
  have ha : IsAlgebraic T (-v i) := by
    refine ⟨derivative g,?_,?_⟩
    · intro hz
      rw [hz,Polynomial.map_zero,eq_comm,derivative_eq_zero,
        natDegree_prod_of_monic _ _ (fun k _ => monic_X_add_C (v k))] at hd
      simp at hd
    · rw [← eval_map_algebraMap,hd]
      exact double_root v hij h
  have hm : IsAlgebraic T (aeval (-v i) g) := by
    by_contra ht
    exact (transcendental_aeval_iff.mp ht).1 ha
  have hz := congrArg (eval (-v i)) he
  rw [eval_add,eval_C,eval_map_algebraMap,eval_prod,prod_eq_zero (mem_univ i) (by simp)] at hz
  rw [eq_neg_of_add_eq_zero_right hz]
  exact mem_algebraicClosure_iff.mp (neg_mem (mem_algebraicClosure_iff.mpr hm))

theorem specialized_independent (v : Fin (s+1) → F s)
    (h : ∀ i : Fin s, ∃ j, ∃ n : ℕ, 0 < n ∧ coord i ^ n = v j)
    (ht : IsAlgebraic (coeffs s v) (E v (s+1))) (hd : d ≤ s) :
    AlgebraicIndependent ℂ (first d (E v)) := by
  let T := coeffs s v
  let L := (algebraicClosure T (F s)).restrictScalars ℂ
  apply first_independent v _ hd
  intro i
  obtain ⟨j,n,hn,he⟩ := h i
  apply isAlgebraic_iff_isIntegral.mpr
  apply IsIntegral.of_pow hn
  rw [he]
  have ha : IsAlgebraic L (v j) := by
    apply algebraic
    intro k
    by_cases hk : k.val < s
    · exact (algebraicClosure T (F s)).algebraMap_mem
        (⟨E v (k.val+1),IntermediateField.subset_adjoin _ _ ⟨⟨k.val,hk⟩,rfl⟩⟩ : T)
    have hc : k.val < s+1 := k.isLt.trans_le (Fintype.card_fin _).le
    rw [show k.val+1 = s+1 by omega]
    exact mem_algebraicClosure_iff.mpr ht
  change IsAlgebraic (algebraicClosure T (F s)) (v j) at ha
  exact (ha.restrictScalars T).isIntegral

theorem zero_independent (hd : d ≤ s) (hn : 0 < N) (i : Fin (s+1)) :
    ∃ v : Fin (s+1) → F s, v i = 0 ∧
      AlgebraicIndependent ℂ (first d (E (v ^ N))) := by
  let v : Fin (s+1) → F s := Fin.insertNth i 0 (@coord s)
  have hi : v i = 0 := Fin.insertNth_apply_same ..
  refine ⟨v,hi,specialized_independent _ (fun k => ⟨i.succAbove k,N,hn,?_⟩) ?_ hd⟩
  · simp [v]
  · have he := top_coefficient (v ^ N)
    rw [Fintype.card_fin,prod_eq_zero (mem_univ i) (by simp [hi,hn.ne'])] at he
    rw [he]
    exact isAlgebraic_zero

theorem diagonal_independent (hd : d ≤ s) (i j : Fin (s+1)) (hij : i ≠ j) :
    ∃ v : Fin (s+1) → F s, v i = v j ∧ AlgebraicIndependent ℂ (first d (E v)) := by
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hij.symm
  let v : Fin (s+1) → F s := Fin.insertNth i (coord l) (@coord s)
  have hi : v i = v (i.succAbove l) := by simp [v]
  refine ⟨v,hi,specialized_independent _ (fun k => ⟨i.succAbove k,1,by decide,?_⟩)
    (last_of_collision v hij hi) hd⟩
  simp [v]

end RPH.FreeClosure
