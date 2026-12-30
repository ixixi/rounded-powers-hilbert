module

public import RPH.SparseRank
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section


/-! Removing a redundant column and solving for a linear combination. -/
noncomputable section
open scoped Classical
namespace RPH.Sparse
variable {s d : ℕ} {K : Type} [Field K]

theorem spare (hds : d < s) (v : (Fin s ⊕ Unit) → Fin d → K) (a : Fin s ⊕ Unit)
    (hv : ∀ L : Fin d → K, (∀ i, i ≠ a → (∑ j, L j * v i j) = 0) → ∀ j, L j = 0) :
    ∃ b : Fin s ⊕ Unit, b ≠ a ∧ ∀ L : Fin d → K,
      (∀ i, i ≠ a → i ≠ b → (∑ j, L j * v i j) = 0) → ∀ j, L j = 0 := by
  let w := fun i : {i // i ≠ a} => v i.val
  obtain ⟨J,f,hf,he,hi⟩ := exists_linearIndependent' K w
  let := Finite.of_injective f hf
  let := Fintype.ofFinite J
  have hn : ¬ Function.Surjective f := by
    intro h
    have hcard := Fintype.card_le_of_surjective f h
    have hd := hi.fintype_card_le_finrank
    rw [Fintype.card_subtype_compl (fun i => i = a),Fintype.card_subtype_eq] at hcard
    simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_unit,Module.finrank_pi] at hd hcard
    omega
  unfold Function.Surjective at hn
  push Not at hn
  obtain ⟨b,hb⟩ := hn
  refine ⟨b.val,b.property,?_⟩
  intro L hL
  apply hv
  intro i hi
  have hm : v i ∈ Submodule.span K (Set.range (w ∘ f)) := by
    rw [he]
    exact Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
  change L ⬝ᵥ v i = 0
  generalize v i = x at hm ⊢
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,rfl⟩ := hx
    exact hL _ (f j).property (fun h => hb j (Subtype.ext h))
  | zero => simp
  | add x y _ _ hx hy => rw [dotProduct_add,hx,hy,add_zero]
  | smul a x _ hx => rw [dotProduct_smul,hx,smul_zero]

theorem rows_combo (v : Fin s → Fin d → K)
    (hv : ∀ L : Fin d → K, (∀ i, (∑ j, L j * v i j) = 0) → ∀ j, L j = 0)
    (u : Fin d → K) : ∃ U : Fin s → K, ∀ j, ∑ i, U i * v i j = u j := by
  let M : Matrix (Fin d) (Fin s) K := Matrix.of fun j i => v i j
  have hi : LinearIndependent K M.row := by
    apply Fintype.linearIndependent_iff.mpr
    intro L h
    apply hv
    intro i
    change ∑ j, L j * M.row j i = 0
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun h i
  obtain ⟨U,hU⟩ := Matrix.mulVec_surjective_iff_rank_eq_card.mpr hi.rank_matrix u
  refine ⟨U,fun j => ?_⟩
  rw [← hU]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

end RPH.Sparse
