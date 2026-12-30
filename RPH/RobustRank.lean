module

public import RPH.RobustCharacters

@[expose] public section


/-! Jacobian rank over a spanning family of characters, including the
case of a single product relation. -/
noncomputable section
open scoped Classical
open Finset
namespace RPH.Sparse
variable {s d J N : ℕ} {I K : Type} [Field K] [Algebra ℂ K]

theorem split_relation [Fintype I] (w : I → Fin s → ℤ) (A B : Fin J → I → Fin d → ℂ)
    (φ : R s →ₐ[ℂ] K) (L : Fin d → K)
    (hL : ∀ a, (∑ j, L j * φ ((grad ∘ splitRows w N A B) j a)) = 0) :
    ∑ i, (∑ j, L j * evalJac N A B (fun i => φ (vecMon (w i) 1 1)) i j) •
      (fun a => (w i a : K)) = 0 := by
  funext a
  have H := hL a
  simp only [Function.comp_apply,grad_split,map_sum,map_mul,evaluateV,
    map_intCast,mul_sum] at H
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,sum_mul]
  rw [sum_comm]
  simpa only [mul_assoc,mul_left_comm,mul_comm] using H

omit [Algebra ℂ K] in
theorem common_relation (w : (Fin s ⊕ Unit) → Fin s → ℤ)
    (hw : ⊤ ≤ Submodule.span ℤ (Set.range w)) (hz : ∑ i, w i = 0)
    (t : Fin s ⊕ Unit → K) (ht : ∑ i, t i • (fun a => (w i a : K)) = 0) :
    ∀ i, t i = t (.inr ()) := by
  let v (j : Fin s) := w (.inl j)
  have hz' : w (.inr ()) = -∑ j, v j := by
    simp only [Fintype.sum_sum_type,Fintype.sum_unique] at hz
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hz)
  have hv : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    apply hw.trans
    apply Submodule.span_le.mpr
    rintro _ ⟨(i|⟨⟩),rfl⟩
    · exact Submodule.subset_span ⟨i,rfl⟩
    · rw [hz']
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨i,rfl⟩)
  have h : ∑ i, (t (.inl i) - t (.inr ())) • (fun a => (v i a : K)) = 0 := by
    simp only [Fintype.sum_sum_type,Fintype.sum_unique,hz'] at ht
    have e : (fun a => ((-∑ j, v j) a : K)) = -∑ j, fun a => (v j a : K) := by
      funext a
      simp [Finset.sum_apply]
    rw [e,smul_neg,smul_sum,← sub_eq_add_neg,← sum_sub_distrib] at ht
    simpa only [sub_smul,v] using ht
  rintro (i | ⟨⟩)
  · exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp (basis_cast (K := K) v hv)
      (fun a => t (.inl a) - t (.inr ())) h i)
  · rfl

end RPH.Sparse
