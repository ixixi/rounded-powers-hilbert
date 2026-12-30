module

public import RPH.RobustCoordinates

@[expose] public section


/-! Root indices and their reciprocal pairs as generators of the torus. -/
noncomputable section
open scoped Classical
open Finset AddMonoidAlgebra
namespace RPH.Sparse
variable {s d J N : ℕ} {I : Type} [Fintype I]

theorem split_reindex {T : Type} [Fintype T] (w : I → Fin s → ℤ) (A : Fin J → I → Fin d → ℂ)
    (N : ℕ) (e : T ≃ I) :
    splitRows (w ∘ e) N (fun j => A j ∘ e) 0 = splitRows w N A 0 := by
  funext j
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

variable (w : I → Fin s → ℤ) (hw : ⊤ ≤ Submodule.span ℤ (Set.range w))
    (A : Fin J → I → Fin d → ℂ) (hn : 0 < N)
include hw hn

theorem robust_free (e : Fin s ≃ I)
    (hr : let V := mixedV (fun j i => A j (e i)) 0
          rI V univ = d ∧ ∀ S : Finset (Fin s), S ≠ univ → S.card + d < s + rI V S) :
    Robust (grad ∘ splitRows w N A 0) := by
  rw [← split_reindex _ _ _ e]
  exact robust_mixed_span hn _ (by rwa [e.surjective.range_comp]) _ _ hr.1 hr.2

theorem robust_pair (e : Fin s ⊕ Fin s ≃ I)
    (hv : ∀ i, w (e (.inr i)) = -w (e (.inl i)))
    (hr : let V := mixedV (fun j i => A j (e (.inl i))) (fun j i => A j (e (.inr i)))
          rI V univ = d ∧ ∀ S : Finset (Fin s), S ≠ univ → S.card + d < s + rI V S) :
    Robust (grad ∘ splitRows w N A 0) := by
  let v := fun i => w (e (.inl i))
  have hs : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    apply hw.trans
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨i,rfl⟩ := e.surjective i
    cases i with
    | inl i => exact Submodule.subset_span ⟨i,rfl⟩
    | inr i => rw [hv]; exact Submodule.neg_mem _ (Submodule.subset_span ⟨i,rfl⟩)
  have he : splitRows (w ∘ e) N (fun j => A j ∘ e) 0 =
      splitRows v N (fun j i => A j (e (.inl i))) (fun j i => A j (e (.inr i))) := by
    funext a
    simp only [splitRows, Fintype.sum_sum_type,Function.comp_apply,hv,Pi.zero_apply,
      vecMon,single_zero,add_zero,v,smul_neg,neg_smul,sum_add_distrib]
  rw [← split_reindex _ _ _ e,he]
  exact robust_mixed_span hn v hs _ _ hr.1 hr.2

theorem robust_product (hd : d < s) (e : Fin s ⊕ Unit ≃ I) (hz : ∑ i, w i = 0)
    (hr : let V := fixedV (fun j i => A j (e i))
          rI V univ = d ∧ ∀ S : Finset (Fin s ⊕ Unit), S ≠ univ → S.card + d < s+1 + rI V S) :
    Robust (grad ∘ splitRows w N A 0) := by
  rw [← split_reindex _ _ _ e]
  exact robust_fixed_span hn (w ∘ e) (by rwa [e.surjective.range_comp]) ((e.sum_comp w).trans hz)
    _ hd hr.1 hr.2

end RPH.Sparse
