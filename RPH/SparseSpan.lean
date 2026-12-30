module

public import RPH.SparseRank

@[expose] public section


/-! Number of generators for a normalized covector. -/
noncomputable section
open scoped Classical
open Module
namespace RPH.Sparse

variable {I K : Type} [Field K] [Algebra ℂ K] {d : ℕ}

theorem span_generators (W : Submodule ℂ K) [FiniteDimensional ℂ W] (h : 1 ∈ W) :
    ∃ t : Finset K, t.card + 1 ≤ finrank ℂ W ∧
      ∀ x ∈ W, x ∈ IntermediateField.adjoin ℂ (↑t : Set K) := by
  let u : W := ⟨1,h⟩
  have hu : u ≠ 0 := fun he => one_ne_zero (congrArg Subtype.val he)
  have hi : LinearIndepOn ℂ id ({u} : Set W) :=
    LinearIndependent.of_subsingleton (⟨u,rfl⟩ : ↥({u} : Set W)) hu
  obtain ⟨b,_,hb,hs,hb'⟩ := exists_linearIndepOn_id_extension hi (Set.subset_univ _)
  have hu' : u ∈ b := hb rfl
  have hli : LinearIndependent ℂ (fun v : b => v.val) := hb'
  let := hli.finite
  let := Fintype.ofFinite b
  let t := (b.toFinset.erase u).image W.subtype
  refine ⟨t,?_,?_⟩
  · have he := Finset.card_erase_add_one (show u ∈ b.toFinset by simpa using hu')
    rw [Set.toFinset_card] at he
    have hle := hli.fintype_card_le_finrank
    have ht : t.card ≤ (b.toFinset.erase u).card := Finset.card_image_le
    omega
  let F := IntermediateField.adjoin ℂ (↑t : Set K)
  have hm : Submodule.span ℂ b ≤ F.toSubalgebra.toSubmodule.comap W.subtype := by
    apply Submodule.span_le.mpr
    intro v hv
    change v.val ∈ F
    by_cases e : v = u
    · rw [e]
      exact F.one_mem
    apply IntermediateField.subset_adjoin
    exact Finset.mem_image.mpr ⟨v,Finset.mem_erase.mpr ⟨e,by simpa using hv⟩,rfl⟩
  intro x hx
  exact hm (hs (Set.mem_univ (⟨x,hx⟩ : W)))

def covector (L : Fin d → K) : (Fin d → ℂ) →ₗ[ℂ] K where
  toFun v := ∑ j, L j * algebraMap ℂ K (v j)
  map_add' u v := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' c v := by
    rw [RingHom.id_apply,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.smul_apply,smul_eq_mul,map_mul,Algebra.smul_def,mul_left_comm]

theorem covector_mem (L : Fin d → K) (i : Fin d) : L i ∈ (covector L).range := by
  refine ⟨Pi.single i 1,?_⟩
  change (∑ j, L j * algebraMap ℂ K ((Pi.single i 1 : Fin d → ℂ) j)) = L i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem projective_span (V : I → Submodule ℂ (Fin d → ℂ)) (S : Finset I)
    (L : Fin d → K) (hl : ∃ j, L j = 1)
    (hv : ∀ i ∈ S, ∀ v ∈ V i, ∑ j, L j * algebraMap ℂ K (v j) = 0) :
    ∃ t : Finset K, t.card + rI V S + 1 ≤ d ∧
      ∀ j, L j ∈ IntermediateField.adjoin ℂ (↑t : Set K) := by
  obtain ⟨i,hi⟩ := hl
  have hu : 1 ∈ (covector L).range := hi ▸ covector_mem L i
  obtain ⟨t,ht,ht'⟩ := span_generators _ hu
  refine ⟨t,?_,fun j => ht' _ (covector_mem L j)⟩
  have h : (⨆ i ∈ S, V i) ≤ (covector L).ker := by
    exact iSup₂_le fun k hk => fun v h => hv k hk v h
  have hm : rI V S ≤ finrank ℂ (covector L).ker := Submodule.finrank_mono h
  have he := (covector L).finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_fin] at he
  omega

end RPH.Sparse
