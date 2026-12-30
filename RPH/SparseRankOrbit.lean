module

public import RPH.SparseRankMap
public import RPH.SparseMixedDefs

@[expose] public section


/-! Averaging the ranks on the whole Galois orbit, before any
identification of reciprocal pairs. -/
noncomputable section
open scoped Classical Pointwise
open Finset Polynomial Module
namespace RPH.Sparse

variable {I : Type} {d J : ℕ}

theorem fixed_rank_image {T : Type} (A : Fin J → I → Fin d → ℂ) [DecidableEq I]
    (S : Finset T) (g : T → I) :
    rI (fixedV A) (S.image g) =
      finrank ℂ (Submodule.span ℂ (Set.range fun a : ↥S × Fin J => A a.2 (g a.1))) := by
  unfold rI
  suffices h : (⨆ i ∈ S.image g, fixedV A i) = Submodule.span ℂ (Set.range fun a : ↥S × Fin J => A a.2 (g a.1)) by rw [h]
  apply le_antisymm
  · apply iSup₂_le
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    apply Submodule.span_mono
    rintro _ ⟨k,rfl⟩
    exact ⟨(⟨j,hj⟩,k),rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact (le_iSup₂_of_le (g i.val) (mem_image_of_mem g i.property) le_rfl :
      fixedV A (g i.val) ≤ _) (Submodule.subset_span (Set.mem_range_self j))

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : ℚ[X]}
    [Fact ((p.map (algebraMap ℚ K)).Splits)]
    (hp : Irreducible p) (ι : K →ₐ[ℚ] ℂ) (β : p.rootSet K)
    (τ : p.rootSet K → (K ≃ₐ[ℚ] K)) (ht : ∀ i, τ i β.val = i.val)
    (b : Fin J → Fin d → K)
    (he : ∀ j (σ μ : K ≃ₐ[ℚ] K), σ β.val = μ β.val → σ ∘ b j = μ ∘ b j)
    (hf : Submodule.span ℂ
      (Set.range fun a : (K ≃ₐ[ℚ] K) × Fin J => ι ∘ a.1 ∘ b a.2) = ⊤)

def orbitV (ι : K →ₐ[ℚ] ℂ) (τ : p.rootSet K → (K ≃ₐ[ℚ] K))
    (b : Fin J → Fin d → K) :=
  fixedV (fun j i => ι ∘ τ i ∘ b j)

include ht he in
theorem orbit_rank_smul (g : p.Gal) (S : Finset (p.rootSet K)) :
    rI (orbitV ι τ b) (g • S) = rI (orbitV ι τ b) S := by
  obtain ⟨σ,rfl⟩ := Gal.restrict_surjective p K g
  let g := Gal.restrict p K σ
  let B := fun j i => ι ∘ τ i ∘ b j
  have hs : rI (fixedV B) S = finrank ℂ (Submodule.span ℂ
      (Set.range fun a : ↥S × Fin J => ι ∘ τ a.1 ∘ b a.2)) := by
    simpa only [Finset.image_id] using! fixed_rank_image B S id
  change rI (fixedV B) (S.image (fun i => g • i)) = rI (fixedV B) S
  rw [fixed_rank_image,hs]
  have heq (j : Fin J) (i : p.rootSet K) : B j (g • i) = ι ∘ σ ∘ τ i ∘ b j := by
    have h := he j (τ (g • i)) (σ * τ i) (by
      rw [ht]
      change (Gal.restrict p K σ • i).val = σ (τ i β.val)
      rw [Gal.restrict_smul,ht])
    exact congrArg (ι ∘ ·) h
  have hre : (fun a : ↥S × Fin J => B a.2 (g • a.1.val)) =
      (fun a => ι ∘ σ ∘ τ a.1.val ∘ b a.2) := funext fun a => heq _ _
  rw [hre]
  exact rank_conj (fun a : ↥S × Fin J => τ a.1 ∘ b a.2) ι σ

omit [Fact ((p.map (algebraMap ℚ K)).Splits)] in
include ht he hf in
theorem orbit_rank_full : rI (orbitV ι τ b) univ = d := by
  apply rI_full
  apply top_unique
  rw [← hf]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨σ,j⟩,rfl⟩
  let i : p.rootSet K := ⟨σ β.val,Polynomial.rootSet_mapsTo σ.toAlgHom β.property⟩
  have h := he j σ (τ i) (ht i).symm
  change ι ∘ σ ∘ b j ∈ _
  rw [h]
  exact (le_iSup₂_of_le i (mem_univ i) le_rfl : orbitV ι τ b i ≤ _)
    (Submodule.subset_span (Set.mem_range_self j))

include hp ht he hf in
theorem orbit_rank_bound (S : Finset (p.rootSet K)) :
    S.card * d ≤ Fintype.card (p.rootSet K) * rI (orbitV ι τ b) S := by
  have := Gal.galAction_isPretransitive p K hp
  have h := rank_average _ p.Gal (orbit_rank_smul ι β τ ht b he) S
  rwa [orbit_rank_full ι β τ ht b he hf] at h

end RPH.Sparse
