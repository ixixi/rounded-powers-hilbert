module

public import RPH.SparseTorusEquiv
public import RPH.SparseRows

@[expose] public section


/-! Transfer the relative algebraic closure calculation to the polynomial
localization, including the inverted product when the product is a row. -/
noncomputable section
open scoped Classical
namespace RPH.Sparse
open FreeClosure
variable {s : ℕ} {I : Type} [Fintype I]

theorem drows_result (E : I → ℕ) (hi : Function.Injective E) (hd : Fintype.card I < s)
    (A B : I → Fin s → ℂ) (ha : ∀ j i, A j i ≠ 0) :
    AlgebraicIndependent ℂ (drows E A B) ∧
    ∀ T : Subalgebra ℂ (FreeClosure.A s), (∀ j, drows E A B j ∈ T) →
      (∀ j, E j = 0 → dprod s (-1) ∈ T) →
      ∀ h : FreeClosure.A s, IsAlgebraic (Algebra.adjoin ℂ (Set.range (drows E A B))) h →
        h ∈ T := by
  obtain ⟨hy,hc⟩ := rows_result E hi hd A B ha
  have hf : Function.Injective (chartMap s) := (torusEquiv s).injective
  rw [← chart_rows]
  have hmap := hy.map' hf
  refine ⟨hmap,?_⟩
  intro T ht ht' h halg
  obtain ⟨z,rfl⟩ := (show Function.Surjective (chartMap s) from (torusEquiv s).surjective) h
  have hz := over_of_map (chartMap s) hf ((over_iff hmap).mpr halg)
  apply hc (Subalgebra.comap (chartMap s) T) ht _ z ((over_iff hy).mp hz)
  intro j hj
  rw [Subalgebra.mem_comap,chart_diag]
  exact ht' j hj

end RPH.Sparse
