module

public import RPH.SparseRank
public import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

@[expose] public section


/-! Ranks can be measured before or after embedding the coefficients.
No extension of an automorphism to the whole complex field is required. -/
noncomputable section
open scoped Classical
open Module
namespace RPH.Sparse
variable {I K L : Type} [Field K] [Field L] {d : ℕ}

theorem span_rank_le [Finite I] (A : I → Fin d → K) (B : I → Fin d → L)
    (h : ∀ (J : Type) (f : J → I), LinearIndependent K (A ∘ f) →
      LinearIndependent L (B ∘ f)) :
    finrank K (Submodule.span K (Set.range A)) ≤ finrank L (Submodule.span L (Set.range B)) := by
  obtain ⟨J,f,hf,he,hi⟩ := exists_linearIndependent' K A
  let := Finite.of_injective f hf
  let := Fintype.ofFinite J
  rw [← he,finrank_span_eq_card hi,← finrank_span_eq_card (h J f hi)]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range f B))

theorem span_rank_map [Finite I] (A : I → Fin d → K) (s : K →+* L) :
    finrank L (Submodule.span L (Set.range fun i => s ∘ A i)) =
      finrank K (Submodule.span K (Set.range A)) := by
  let := s.toAlgebra
  have he (J : Type) (f : J → I) :
      LinearIndependent L ((fun i => s ∘ A i) ∘ f) ↔ LinearIndependent K (A ∘ f) :=
    linearIndependent_algebraMap_comp_iff (R := K) (S := L) (v := A ∘ f)
  exact le_antisymm (span_rank_le _ _ fun J f => (he J f).mp)
    (span_rank_le _ _ fun J f => (he J f).mpr)

variable [Algebra ℚ K] [Finite I]

theorem rank_emb (A : I → Fin d → K) (s : K →ₐ[ℚ] ℂ) :
    finrank ℂ (Submodule.span ℂ (Set.range fun i => s ∘ A i)) =
      finrank K (Submodule.span K (Set.range A)) :=
  span_rank_map A s.toRingHom

theorem rank_conj (A : I → Fin d → K) (s : K →ₐ[ℚ] ℂ) (γ : K ≃ₐ[ℚ] K) :
    finrank ℂ (Submodule.span ℂ (Set.range fun i => s ∘ γ ∘ A i)) =
      finrank ℂ (Submodule.span ℂ (Set.range fun i => s ∘ A i)) :=
  (rank_emb A (s.comp γ.toAlgHom)).trans (rank_emb A s).symm

end RPH.Sparse
