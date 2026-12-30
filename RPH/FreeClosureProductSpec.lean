module

public import RPH.FreeClosureProductOps

@[expose] public section


/-! On the twisted reflection hyperplane the missing linear coefficient
is recovered algebraically from a repeated root. -/
noncomputable section
open scoped Classical
open Finset Polynomial
namespace RPH.FreeClosure
open Coordinate Newton Dominance

variable {s d N : ℕ} {I : Type} [Fintype I]

theorem linear_of_collision (v : I → F s) (hc : Fintype.card I = s+2)
    {c : ℂ} (hn : c ≠ 0) (hp : ∏ i, v i = algebraMap ℂ (F s) c)
    {i j : I} (hij : i ≠ j) (h : v i = v j) :
    IsAlgebraic (coeffs s v) (E v (s+1)) := by
  let T := coeffs s v
  let a : Fin s → T := fun k => ⟨E v (k.val+1),
    IntermediateField.subset_adjoin _ _ ⟨k,rfl⟩⟩
  let g : Polynomial T := X^(s+2) + ∑ k : Fin s, C (a k) * X^(s+2-(k.val+1))
    + C (algebraMap ℂ T c)
  have ht : E v (s+2) = algebraMap ℂ (F s) c := by rw [← hc,top_coefficient,hp]
  let P := ∏ k, (X+C (v k))
  have he : g.map (algebraMap T (F s)) + C (E v (s+1)) * X = P := by
    unfold P
    rw [← vieta,hc,Groups.monicFamily,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
    simp [g,Polynomial.map_sum,first,ht,← add_assoc,← IsScalarTower.algebraMap_apply]
    rw [add_right_comm]
  have hd := congrArg derivative he
  rw [map_add,derivative_map,derivative_mul,derivative_C,zero_mul,zero_add,derivative_X,
    mul_one] at hd
  have hr : eval (-v i) P = 0 := by
    unfold P
    rw [eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp)
  have hr' : eval (-v i) (derivative P) = 0 := double_root v hij h
  have ha : IsAlgebraic T (-v i) := by
    refine ⟨X * derivative g - g,?_,?_⟩
    · intro hz
      have hx := congrArg (eval 0) hz
      have heval (k : Fin s) : (0 : T) ^ (s+1-k.val) = 0 := zero_pow (by omega)
      simp [g,eval_finsetSum,heval] at hx
      exact hn hx
    · rw [← eval_map_algebraMap,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_X]
      have e : X * (derivative g).map (algebraMap T (F s)) - g.map (algebraMap T (F s)) =
          X * derivative P - P := by
        rw [← hd,← he]
        ring
      rw [e,eval_sub,eval_mul,hr',hr,mul_zero,sub_zero]
  have hm : IsAlgebraic T (aeval (-v i) (derivative g)) := by
    by_contra ht'
    exact (transcendental_aeval_iff.mp ht').1 ha
  rw [← hd,eval_add,eval_C,eval_map_algebraMap] at hr'
  rw [eq_neg_of_add_eq_zero_right hr']
  exact mem_algebraicClosure_iff.mp (neg_mem (mem_algebraicClosure_iff.mpr hm))

end RPH.FreeClosure
