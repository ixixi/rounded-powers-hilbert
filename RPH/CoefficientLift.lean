module

public import RPH.CoefficientRoots
public import RPH.CoefficientChart

@[expose] public section


/-! Lifting any ordered list, including lists with repetitions.
For the fixed product only the last lift is constrained. -/
noncomputable section
open scoped Classical
open Polynomial RPH.FreeClosure
namespace RPH.Coefficient
variable {s N : ℕ} {I : Type} {K : Type} [Field K]

theorem correct (ρ : Kˣ) (x : Index s → K) (hx : ∏ i, x i = (↑(ρ ^ N) : K))
    (y : Fin s → Kˣ) (hy : ∀ i, (↑(y i ^ N) : K) = x (.inl i)) :
    (∏ i, complete ρ y i) = ρ ∧ powered N (complete ρ y) = x := by
  refine ⟨complete_prod _ _,?_⟩
  rw [← fixed_eq]
  have h := fixed_prod N (ρ ^ N) y
  rw [← hx,Fintype.prod_sum_type,Fintype.prod_sum_type] at h
  have hz : (∏ i : Fin s, x (.inl i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => (hy i) ▸ (y i ^ N).ne_zero)
  have he : (fun i : Fin s => fixed N (ρ ^ N) y (.inl i)) = fun i => x (.inl i) := funext hy
  simp only [Fintype.prod_unique, he] at h
  funext i
  cases i with
  | inl i => exact hy i
  | inr u =>
    cases u
    exact mul_left_cancel₀ hz h

variable [IsAlgClosed K]

theorem lift_order (hn : 0 < N) (x : I → K) (hx : ∀ i, x i ≠ 0) :
    ∃ y : I → Kˣ, powered N y = x := by
  choose y hy using fun i => lift hn (x i) (hx i)
  exact ⟨y,funext hy⟩

theorem lift_fixed (hn : 0 < N) (ρ : Kˣ) (x : Index s → K)
    (hx : ∏ i, x i = (↑(ρ ^ N) : K)) :
    ∃ y : Fin s → Kˣ, (∏ i, complete ρ y i) = ρ ∧ powered N (complete ρ y) = x := by
  have h : ∀ i, x i ≠ 0 :=
    fun i => Finset.prod_ne_zero_iff.mp (hx.symm ▸ (ρ ^ N).ne_zero) i (Finset.mem_univ _)
  choose y hy using fun i => lift hn (x (.inl i)) (h _)
  exact ⟨y,correct ρ x hx y hy⟩

theorem lift_side (hn : 0 < N) (w : K) : ∃ y : Kˣ, side N y = w := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (X ^ 2 - C w * X + 1)
    (fun h => (by decide : (2 : ℕ) ≠ 0)
      ((quadratic w).2.symm.trans (by simp [natDegree,h])))
  rw [IsRoot.def,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C,eval_one] at hx
  have hnz : x ≠ 0 := by rintro rfl; simp at hx
  obtain ⟨y,hy⟩ := lift hn x hnz
  refine ⟨y,?_⟩
  apply (y ^ N).isUnit.mul_left_inj.mp
  rw [side,add_mul,Units.inv_mul,hy]
  linear_combination hx

theorem lift_pairs (hn : 0 < N) (x : I → K) :
    ∃ y : I → Kˣ, side N ∘ y = x := by
  choose y hy using fun i => lift_side hn (x i)
  exact ⟨y,funext hy⟩

end RPH.Coefficient
