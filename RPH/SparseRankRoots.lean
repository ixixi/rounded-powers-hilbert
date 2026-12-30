module

public import RPH.SparseRankOrbit

@[expose] public section


/-! Transfer the density inequality on the Galois orbit to ordered
coefficient blocks, including arbitrary partitions into pairs. -/
noncomputable section
open scoped Classical
open Finset Polynomial
namespace RPH.Sparse

variable {I : Type} [Fintype I] {s d J : ℕ}

theorem rank_from_density (V : I → Submodule ℂ (Fin d → ℂ))
    (hp : d < Fintype.card I)
    (h : ∀ S : Finset I, S.card * d ≤ Fintype.card I * rI V S) :
    rI V univ = d ∧ ∀ S, S ≠ univ → S.card + d < Fintype.card I + rI V S := by
  constructor
  · have hu := h univ
    rw [card_univ] at hu
    exact le_antisymm (rI_le _ _) (Nat.le_of_mul_le_mul_left hu (Nat.zero_lt_of_lt hp))
  · intro S hs
    have hm := h S
    have hin := (Finset.card_lt_iff_ne_univ S).mpr hs
    by_contra! hc
    have hl := Nat.mul_le_mul_left (Fintype.card I) hc
    zify at hm hp hin hl
    nlinarith [mul_pos (sub_pos.mpr hp) (sub_pos.mpr hin)]

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : ℚ[X]}
    [Fact ((p.map (algebraMap ℚ K)).Splits)]
    (hp : Irreducible p) (ι : K →ₐ[ℚ] ℂ) (β : p.rootSet K)
    (τ : p.rootSet K → (K ≃ₐ[ℚ] K)) (ht : ∀ i, τ i β.val = i.val)
    (b : Fin J → Fin d → K)
    (he : ∀ j (σ μ : K ≃ₐ[ℚ] K), σ β.val = μ β.val → σ ∘ b j = μ ∘ b j)
    (hf : Submodule.span ℂ
      (Set.range fun a : (K ≃ₐ[ℚ] K) × Fin J => ι ∘ a.1 ∘ b a.2) = ⊤)
    (hd : d < s)

include hp ht he hf
theorem orbit_density (e : I ≃ p.rootSet K) (V : I → Submodule ℂ (Fin d → ℂ))
    (hw : ∀ i, orbitV ι τ b (e i) ≤ V i) (S : Finset I) :
    S.card * d ≤ Fintype.card I * rI V S := by
  have h := orbit_rank_bound hp ι β τ ht b he hf (S.image e)
  rw [Finset.card_image_of_injective _ e.injective,← Fintype.card_congr e] at h
  apply h.trans
  apply Nat.mul_le_mul_left
  apply Submodule.finrank_mono
  apply iSup₂_le
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  exact le_iSup₂_of_le i hi (hw i)

include hd
theorem rank_root_free (e : Fin s ≃ p.rootSet K) :
    let V := mixedV (fun j i => ι ∘ τ (e i) ∘ b j) 0
    rI V univ = d ∧ ∀ S, S ≠ univ → S.card + d < Fintype.card (Fin s) + rI V S := by
  intro V
  apply rank_from_density V (by simpa using hd)
  apply orbit_density hp ι β τ ht b he hf e
  intro i
  apply Submodule.span_mono
  rintro _ ⟨k,rfl⟩
  exact ⟨Sum.inl k,rfl⟩

theorem rank_root_fixed (e : Fin s ⊕ Unit ≃ p.rootSet K) :
    let V := fixedV (fun j i => ι ∘ τ (e i) ∘ b j)
    rI V univ = d ∧ ∀ S, S ≠ univ → S.card + d < Fintype.card (Fin s ⊕ Unit) + rI V S := by
  intro V
  apply rank_from_density V (by simp; omega)
  exact orbit_density hp ι β τ ht b he hf e V (fun _ => le_rfl)

/-- Averaging on the original orbit and taking unions of pairs
avoids any choice of representatives in the group action. -/
theorem rank_root_pair (e : Fin s ⊕ Fin s ≃ p.rootSet K) :
    let V := mixedV (fun j i => ι ∘ τ (e (.inl i)) ∘ b j)
      (fun j i => ι ∘ τ (e (.inr i)) ∘ b j)
    rI V univ = d ∧ ∀ S, S ≠ univ → S.card + d < Fintype.card (Fin s) + rI V S := by
  intro V
  apply rank_from_density V (by simpa using hd)
  intro S
  have h := orbit_rank_bound hp ι β τ ht b he hf ((S.disjSum S).image e)
  rw [Finset.card_image_of_injective _ e.injective,Finset.card_disjSum,
    ← Fintype.card_congr e,Fintype.card_sum] at h
  have hm : rI (orbitV ι τ b) ((S.disjSum S).image e) ≤ rI V S := by
    apply Submodule.finrank_mono
    apply iSup₂_le
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    cases i with
    | inl i =>
      apply le_iSup₂_of_le i (by simpa using hi : i ∈ S)
      apply Submodule.span_mono
      rintro _ ⟨k,rfl⟩
      exact ⟨Sum.inl k,rfl⟩
    | inr i =>
      apply le_iSup₂_of_le i (by simpa using hi : i ∈ S)
      apply Submodule.span_mono
      rintro _ ⟨k,rfl⟩
      exact ⟨Sum.inr k,rfl⟩
  have h' := h.trans (Nat.mul_le_mul_left _ hm)
  rw [add_mul,add_mul] at h'
  omega

end RPH.Sparse
