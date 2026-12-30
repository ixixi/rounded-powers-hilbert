module

public import RPH.JointDirect
public import Mathlib.FieldTheory.LinearDisjoint

@[expose] public section

/-! Linear disjointness inside the common splitting field. -/
noncomputable section
open Polynomial IntermediateField Module
open scoped Classical
namespace RPH.Joint

variable {K L I : Type} [Field K] [Field L] [Algebra K L] [Fintype I]

omit [Fintype I] in
theorem rank_bound (T : I → IntermediateField K L) (s : Finset I) :
    finrank K ↥(⨆ i ∈ s, T i) ≤ ∏ i ∈ s, finrank K (T i) := by
  induction s using Finset.induction_on with
  | empty =>
    have h : (⨆ i ∈ (∅ : Finset I), T i) = ⊥ :=
      bot_unique (iSup_le fun i => iSup_le fun hi => (Finset.notMem_empty i hi).elim)
    rw [h,IntermediateField.finrank_bot,Finset.prod_empty]
  | @insert i s hi ih =>
    rw [Finset.iSup_insert,Finset.prod_insert hi]
    exact (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul_left _ ih)

theorem disjoint_of_degree (T : I → IntermediateField K L) [∀ i, FiniteDimensional K (T i)]
    (h : finrank K ↥(⨆ i ∈ Finset.univ, T i) = ∏ i, finrank K (T i)) (i : I) :
    (T i).LinearDisjoint (⨆ j ∈ Finset.univ.erase i, T j : IntermediateField K L) := by
  apply IntermediateField.LinearDisjoint.of_finrank_sup
  refine le_antisymm (IntermediateField.finrank_sup_le _ _) ?_
  rw [← Finset.iSup_insert,Finset.insert_erase (Finset.mem_univ i),h,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact Nat.mul_le_mul_left _ (rank_bound _ _)

/-- The splitting field of a factor, embedded in the splitting field of the product. -/
def component (P : I → K[X]) (i : I) :
    IntermediateField K (∏ j, P j).SplittingField :=
  IntermediateField.adjoin K ((P i).rootSet (∏ j, P j).SplittingField)

/-- Every factor's splitting field is linearly disjoint from the compositum of
all the other factors' splitting fields at this same specialization. -/
theorem Direct.linearDisjoint {d : I → ℕ} {P : I → K[X]} (H : Direct d P) (i : I) :
    (component P i).LinearDisjoint (⨆ j ∈ Finset.univ.erase i, component P j :
      IntermediateField K (∏ j, P j).SplittingField) := by
  have h := H.separable.ne_zero
  have hs (j : I) : (P j).IsSplittingField K (component P j) :=
    IntermediateField.adjoin_rootSet_isSplittingField
      ((SplittingField.splits _).of_dvd (map_ne_zero h)
        ((map_dvd_map' _).mpr (Finset.dvd_prod_of_mem P (Finset.mem_univ j))))
  let : ∀ j, FiniteDimensional K (component P j) :=
    fun j => IsSplittingField.finiteDimensional _ (P j)
  let : (∏ j, P j).IsSplittingField K
      (⨆ j ∈ Finset.univ, component P j : IntermediateField K (∏ j, P j).SplittingField) :=
    IntermediateField.isSplittingField_iSup h (fun j _ => hs j)
  refine disjoint_of_degree (component P) ?_ i
  rw [(IsSplittingField.algEquiv (⨆ j ∈ Finset.univ, component P j :
    IntermediateField K (∏ j, P j).SplittingField)
    (∏ j, P j)).toLinearEquiv.finrank_eq,H.joint_degree]
  exact Finset.prod_congr rfl fun j _ =>
    (IsSplittingField.algEquiv (component P j) (P j)).toLinearEquiv.finrank_eq.symm

end RPH.Joint
