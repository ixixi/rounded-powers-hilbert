module

public import RPH.FiniteMatrixRank

@[expose] public section


/-! Deletion in the three charts and the full finite range of the appendix. -/
noncomputable section
open RPH.Laurent RPH.Box Module
open scoped Classical

namespace RPH.FiniteMatrix

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

variable (B a : ℕ) (v : Fin 3)

def kept := V B \ omitted B a v

theorem kept_injective : Function.Injective (combine B a v (kept B a v)) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨u,hf,hg⟩ := (relation a v x.1.val x.2.val).mp hx
  have h : u.coeff.support ⊆ W B a := by
    apply (restriction B a v u).mp
    rw [← hg,show u * A a = -x.1.val by rw [hf,neg_neg]]
    exact ⟨(-x.1).property,fun _ hy => (Finset.mem_sdiff.mp (x.2.property hy)).1⟩
  have hu : u = 0 := by
    by_contra hn
    obtain ⟨y,hy⟩ := exists_lead (weight v) hn
    have hz := (hy.mul (lead v a)).1
    rw [← hg] at hz
    exact (Finset.mem_sdiff.mp (x.2.property hz)).2 (Finset.mem_image_of_mem _ (h hy.1))
  rw [hu,zero_mul,neg_zero] at hf
  rw [hu,zero_mul] at hg
  exact Prod.ext (Subtype.ext hf) (Subtype.ext hg)

theorem kept_rank :
    finrank K (columns B a v (kept B a v)) = 2*(B+1)^2 - (B+1-a)^2 := by
  rw [columns_eq,LinearMap.finrank_range_of_inj (kept_injective B a v),Module.finrank_prod,
    dimension,dimension,kept,Finset.card_sdiff_of_subset (omitted_subset B a v),
    card_V,card_omitted]
  have h := Finset.card_le_card (omitted_subset B a v)
  rw [card_omitted,card_V] at h
  omega

theorem same_columns : columns B a v (kept B a v) = columns B a v (V B) := by
  have h : columns B a v (kept B a v) ≤ columns B a v (V B) := by
    rw [columns_eq,columns_eq]
    rintro _ ⟨x,rfl⟩
    exact ⟨(x.1,⟨x.2.val,fun _ hy => (Finset.mem_sdiff.mp (x.2.property hy)).1⟩),rfl⟩
  have : FiniteDimensional K (columns B a v (V B)) := by
    rw [columns_eq]
    infer_instance
  exact Submodule.eq_of_le_of_finrank_le h (by rw [full_rank,kept_rank])

/-- Width, exponent and chart in the finite computation. -/
def tests : Finset (ℕ × ℕ × Fin 3) :=
  Finset.Icc 1 9 ×ˢ (Finset.Icc 1 4 ×ˢ Finset.univ)

theorem mem_tests : (B,a,v) ∈ tests ↔ (1 ≤ B ∧ B ≤ 9) ∧ (1 ≤ a ∧ a ≤ 4) := by
  simp [tests]

theorem matrices_108 :
    tests.card = 108 ∧
      (∀ t ∈ tests, let B := t.1; let a := t.2.1; let v := t.2.2
        columns B a v (kept B a v) = columns B a v (V B) ∧
        finrank K (columns B a v (V B)) = 2*(B+1)^2 - (B+1-a)^2 ∧
        finrank K (columns B a v (kept B a v)) = 2*(B+1)^2 - (B+1-a)^2 ∧
        (∑ w, ∑ x ∈ omitted B a w, weight w x) = (a : ℤ) * ((B+1-a : ℕ) : ℤ)^2) := by
  constructor
  · norm_num [tests,Finset.card_product]
  · rintro ⟨B,a,v⟩ _
    exact ⟨same_columns B a v,full_rank B a v,kept_rank B a v,deleted_weight B a⟩

end RPH.FiniteMatrix
