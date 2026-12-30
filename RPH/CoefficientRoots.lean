module

public import RPH.CoefficientElementary

@[expose] public section


/-! Full lists with multiplicities. In particular, no separability
or avoidance of special values is imposed on the target. -/
noncomputable section
open scoped Classical
open Polynomial RPH.Groups RPH.FreeClosure
namespace RPH.Coefficient
variable {s d N : ℕ} {I : Type} [Fintype I] {K : Type} [Field K]

def signed (v : Fin d → K) (i : Fin d) := (-1 : K) ^ (i.val+1) * v i

theorem signs (x : I → K) :
    first d (fun i => -x i) = signed (first d x) := by
  funext j
  unfold signed first elem
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.prod_neg, (Finset.mem_powersetCard.mp ht).2]

theorem roots (hc : Fintype.card I = d) (x : I → K) :
    monicFamily (signed (first d x)) = ∏ i, (X - C (x i)) := by
  subst d
  rw [← signs,vieta]
  simp only [map_neg,sub_eq_add_neg]

theorem ordering (hc : Fintype.card I = d) (x y : I → K) :
    first d x = first d y ↔ ∃ π : Equiv.Perm I, x = y ∘ π := by
  subst d
  constructor
  · intro h
    obtain ⟨π,hπ⟩ := perm_of_prod x y ((vieta x).symm.trans
      ((congrArg monicFamily h).trans (vieta y)))
    exact ⟨π,funext hπ⟩
  · rintro ⟨π,rfl⟩
    exact order _ _

variable [IsAlgClosed K]

theorem split (hc : Fintype.card I = d) (v : Fin d → K) :
    ∃ x : I → K, first d x = v := by
  have hm : (monicFamily v).Monic ∧ (monicFamily v).natDegree = d := by
    cases d with
    | zero => simp [monicFamily]
    | succ n => exact Joint.shape (Nat.succ_pos n) _
  have hs := IsAlgClosed.splits (monicFamily v)
  obtain ⟨x,hx⟩ := Joint.enum_roots _ (hs.natDegree_eq_card_roots.symm.trans hm.2)
  let e := Fintype.equivFinOfCardEq hc
  refine ⟨fun i => -x (e i),coeff_eq hc _ _ ?_⟩
  rw [hs.eq_prod_roots_of_monic hm.1,← hx]
  rw [← e.prod_comp (fun i => X - C (x i))]
  simp only [map_neg,sub_eq_add_neg]

theorem lift (hn : 0 < N) (a : K) (ha : a ≠ 0) :
    ∃ y : Kˣ, (↑(y ^ N) : K) = a := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq a hn
  have h : y ≠ 0 := by
    rintro rfl
    exact ha (hy.symm.trans (zero_pow hn.ne'))
  exact ⟨Units.mk0 y h,by rw [Units.val_pow_eq_pow_val]; exact hy⟩

end RPH.Coefficient
