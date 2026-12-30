module

public import RPH.SparseContraction
public import RPH.SparseEvaluateRank

@[expose] public section


/-! Relative algebraic closure for separated Laurent families of full coefficient rank. -/
noncomputable section
open scoped Classical
open RPH.Laurent AddMonoidAlgebra Finset
namespace RPH.Sparse
variable {s d J : ℕ}

/-- Positive and negative powers are allowed, with coefficient vectors of full collective rank. -/
theorem mixed_rows (N : ℕ) (hn : 0 < N) (A B : Fin J → Fin s → Fin d → ℂ) (hd : d < s)
    (hf : rI (mixedV A B) univ = d)
    (hr : ∀ S : Finset (Fin s), S ≠ univ → S.card + d < s + rI (mixedV A B) S) :
    AlgebraicIndependent ℂ (splitRows standard N A B) ∧ ∀ h : R s,
      IsAlgebraic (Algebra.adjoin ℂ (Set.range (splitRows standard N A B))) h →
      h ∈ Algebra.adjoin ℂ (Set.range (splitRows standard N A B)) := by
  apply good_of_robust _ (mixed_robust N hn A B hd hf hr)
  intro W hw
  obtain ⟨a,ha⟩ := outside A B hf W hw
  have ho := omit_standard hn A B hf hr a
  have hntr (i) (hi : i ≠ a) : Along (weight a) (standard i) 0 := by
    simpa [hi] using along_standard a i
  have h₁ : Bounds (grad ∘ splitRows standard N A B) (V standard N A B a)
      (weight a) := bounds_standard ho hntr
  have h₂ : Bounds (grad ∘ splitRows standard N A B) (V standard N A B a)
      (-weight a) := bounds_standard ho
    (fun i hi => by simpa using (hntr i hi).neg)
  have hu : Along (weight a) (standard a) 1 := by simpa using along_standard a a
  rcases ha with ha|ha
  · obtain ⟨v,hv,h⟩ := contract_pos hn W hu h₁ h₂ ha
    exact ⟨v,_,hv,h⟩
  · have h₃ : Bounds (grad ∘ splitRows standard N A B) (V standard N A B a)
        (- -weight a) := by rw [neg_neg]; exact h₁
    obtain ⟨v,hv,h⟩ := contract_neg hn W hu.neg h₂ h₃ ha
    exact ⟨v,_,hv,h⟩

/-- Positive powers with one product relation among the variables. -/
theorem fixed_rows (N : ℕ) (hn : 0 < N) (A : Fin J → (Fin s ⊕ Unit) → Fin d → ℂ)
    (hd : d < s) (hf : rI (fixedV A) univ = d)
    (hr : ∀ S : Finset (Fin s ⊕ Unit), S ≠ univ → S.card + d < s+1 + rI (fixedV A) S) :
    AlgebraicIndependent ℂ (splitRows fixedShape N A 0) ∧ ∀ h : R s,
      IsAlgebraic (Algebra.adjoin ℂ (Set.range (splitRows fixedShape N A 0))) h →
      h ∈ Algebra.adjoin ℂ (Set.range (splitRows fixedShape N A 0)) := by
  apply good_of_robust _ (fixed_robust N hn A hd hf hr)
  intro W hw
  obtain ⟨a,ha⟩ := outside A 0 (by rwa [mixed_fixed]) W hw
  have hA : ∃ k, A k a ∉ W := ha.resolve_right (by simp)
  obtain ⟨b,hb,ho⟩ := spare hd
    (fun i j => algebraMap (R s) (Fr s) (V fixedShape N A 0 i j)) a
    (omit_fixed hn A hf hr a)
  have hh : OmittingTwo (V fixedShape N A 0) a b := ho
  have ht : Along (coordWeight a - coordWeight b) (fixedShape a) 1 := by
    simpa [Ne.symm hb] using along_difference a b a
  have hl : Bounds (grad ∘ splitRows fixedShape N A 0) (V fixedShape N A 0 b)
      (-(coordWeight a - coordWeight b)) := by
    rw [neg_sub]
    exact bounds_fixed hn hh.symm (Ne.symm hb)
  obtain ⟨v,hv,h⟩ := contract_pos hn W ht (bounds_fixed hn hh hb) hl hA
  exact ⟨v,_,hv,h⟩

end RPH.Sparse
