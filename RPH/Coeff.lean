module

public import RPH.RealThreshold

@[expose] public section


/-! The positive-degree coefficient matrix and the rational row space at a residue.
Column j represents degree j + 1. -/
noncomputable section
open scoped Classical
namespace RPH.Coeff
variable {J k : ℕ}

def center (X : ℝ) (A : Fin J → Fin k → ℝ) (m : ℕ) (i : Fin k) : ℝ :=
  ∑ j, A j i * (X ^ (j.val + 1)) ^ m

def independent (A : Fin J → Fin k → ℝ) : Prop :=
  LinearIndependent ℚ (fun i => fun j => A j i)

def space (X : ℝ) (A : Fin J → Fin k → ℝ) (h c : ℕ) :
    Submodule ℚ (Fin k → ℚ) where
  carrier := {l | ∀ j, (∑ i, (l i : ℝ) * A j i) * X ^ ((j.val+1)*c) ∈
    IntermediateField.adjoin ℚ ({X^h} : Set ℝ)}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv j
    simp only [Pi.add_apply,Rat.cast_add,add_mul,Finset.sum_add_distrib]
    simpa only [add_mul] using add_mem (hu j) (hv j)
  smul_mem' := by
    intro a u hu j
    simp only [Pi.smul_apply,smul_eq_mul,Rat.cast_mul,mul_assoc,← Finset.mul_sum]
    exact mul_mem (by simp) (hu j)

theorem mem_space {X : ℝ} {A : Fin J → Fin k → ℝ} {h c : ℕ} {l : Fin k → ℚ} :
    l ∈ space X A h c ↔ ∀ j, (∑ i, (l i : ℝ) * A j i) * X ^ ((j.val+1)*c) ∈
      IntermediateField.adjoin ℚ ({X^h} : Set ℝ) := Iff.rfl

def good (X : ℝ) (A : Fin J → Fin k → ℝ) : Prop :=
  independent A ∧
  ∀ h, IsLeast {n : ℕ | 0 < n ∧ (Main.Pisot (X^n) ∨ Main.Salem (X^n))} h →
    ∀ c < h, Module.finrank ℚ (space X A h c) < Main.threshold_rank (X^h)

end RPH.Coeff
