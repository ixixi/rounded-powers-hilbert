module

public import RPH.CoeffRank
public import RPH.SparseRankMap

@[expose] public section


/-! Rank of the conjugated coefficient vectors over the complex numbers. -/
noncomputable section
open scoped Classical
open Finset Module
namespace RPH.Coeff
variable {k J c h d : ℕ} {X : ℝ} {A : Fin J → Fin k → ℝ}
  {K : Type} [Field K] [NumberField K]
  {π : (Fin k → K) →ₗ[K] (Fin d → K)}

theorem full_of_no_row [IsGalois ℚ K] (W : Submodule K (Fin d → K))
    (hw : ∀ (σ : K ≃ₐ[ℚ] K) (x : Fin d → K), x ∈ W → σ ∘ x ∈ W)
    (hz : ∀ l, W ≤ LinearMap.ker (row K l) → l = 0) :
    W = ⊤ := by
  have hf := quotient_dimension (L := ⊥) hw (fun l => by
    rw [Submodule.mem_bot]
    refine ⟨hz l,?_⟩
    rintro rfl v _
    simp [LinearMap.mem_ker,row_apply])
  have h : finrank K W = d := by simpa using hf
  exact Submodule.eq_top_of_finrank_eq (by simpa using h)

namespace Data
variable (D : Data X A K)

theorem projected_full (ha : independent A) (ho : Function.Surjective π)
    (hr : Frame.RationalProjection π) (c : ℕ) :
    Submodule.span K (Set.range fun p : (K ≃ₐ[ℚ] K) × Fin J =>
      p.1 ∘ π (D.coefficient c p.2)) = ⊤ := by
  let := D.f.galois
  apply full_of_no_row
  · intro σ x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨τ,j⟩,rfl⟩ := hy
      exact Submodule.subset_span ⟨(τ.trans σ,j),rfl⟩
    | zero => rw [show σ ∘ (0 : Fin d → K) = 0 by funext i; simp]; exact Submodule.zero_mem _
    | add a b _ _ ha hb =>
      convert Submodule.add_mem _ ha hb using 1
      funext i; simp
    | smul t a _ ha =>
      convert Submodule.smul_mem _ (σ t) ha using 1
      funext i; simp
  · intro l hl
    obtain ⟨r,hrows⟩ := rational_rows hr
    apply combine_injective ho hrows
    rw [map_zero]
    apply funext
    apply (D.independent_iff c).mp ha (combine r l)
    intro j
    rw [combine_apply hrows]
    exact LinearMap.mem_ker.mp (hl (Submodule.subset_span ⟨(AlgEquiv.refl,j),rfl⟩))

theorem conjugated_full (ha : independent A) (ho : Function.Surjective π)
    (hr : Frame.RationalProjection π) (c : ℕ) :
    Submodule.span ℂ (Set.range fun p : (K ≃ₐ[ℚ] K) × Fin J =>
      D.f.incl ∘ p.1 ∘ π (D.coefficient c p.2)) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [Sparse.rank_emb (fun p : (K ≃ₐ[ℚ] K) × Fin J => p.1 ∘ π (D.coefficient c p.2)),
    D.projected_full ha ho hr]
  simp

theorem conjugated_eq (hh : h = Rank.collapse D.f.incl D.x)
    (hp : 0 < h) (hr : Frame.RationalProjection π) (hk : LinearMap.ker π = D.frame.W c)
    (j : Fin J) {σ τ : K ≃ₐ[ℚ] K} (ht : σ (D.x^h) = τ (D.x^h)) :
    σ ∘ π (D.coefficient c j) = τ ∘ π (D.coefficient c j) := by
  let u := τ.trans σ.symm
  have hu : u (D.x^h) = D.x^h := by
    change σ.symm (τ _) = _
    rw [← ht,σ.symm_apply_apply]
  have hg := (D.grows_iff hh hp u).mpr hu
  have H := D.frame.projected_unique π hk
    ((D.grows_monomial j u).mpr hg) ((D.grows_monomial j AlgEquiv.refl).mpr D.growth)
  change π (u.symm ∘ D.seed c (u (D.monomial j))) = π (D.seed c (D.monomial j)) at H
  rw [D.fixes_monomial j hh hp u hg,D.seed_eq,Projection.rational_commutes hr] at H
  funext i
  apply τ.symm.injective
  change τ.symm (σ _) = τ.symm (τ _)
  rw [τ.symm_apply_apply]
  exact congrFun H i

end Data
end RPH.Coeff
