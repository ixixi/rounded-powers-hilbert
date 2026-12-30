module

public import RPH.CoeffCoordinates
public import RPH.SparseRankRoots

@[expose] public section


/-! Conjugate orbits in the three rank cases. -/
noncomputable section
open scoped Classical
open Finset Polynomial
namespace RPH.Coeff
open Survivors
variable {s d J : ℕ}

theorem standard {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (HM : Mixed) (HF : Fixed) (ι : K →ₐ[ℚ] ℂ) {x : K}
    (hx : 1 < ‖ι x‖) (hi : IsIntegral ℤ x)
    (hh : ∀ σ : K ≃ₐ[ℚ] K, σ x ≠ x → ‖ι (σ x)‖ ≤ 1)
    (hs : s = conjugateRank ι x)
    (w : (minpoly ℚ x).rootSet K → Fin s → ℤ) (hw : Survivors.Lattice (fun γ => γ.val) w)
    (τ : (minpoly ℚ x).rootSet K → (K ≃ₐ[ℚ] K)) (ht : ∀ i, τ i x = i.val)
    (b : Fin J → Fin d → K)
    (heq : ∀ j (σ μ : K ≃ₐ[ℚ] K), σ x = μ x → σ ∘ b j = μ ∘ b j)
    (hf : Submodule.span ℂ (Set.range fun p : (K ≃ₐ[ℚ] K) × Fin J =>
      ι ∘ p.1 ∘ b p.2) = ⊤)
    (hd : d < s) (N : ℕ) (hn' : 0 < N) :
    RegularMap (family w (fun j i => ι ∘ τ i ∘ b j) N) := by
  let p := minpoly ℚ x
  have hp : Irreducible p := minpoly.irreducible (Algebra.IsIntegral.isIntegral _)
  let : Fact ((p.map (algebraMap ℚ K)).Splits) := ⟨Normal.splits inferInstance _⟩
  let β : p.rootSet K := ⟨x,(mem_rootSet_of_ne hp.ne_zero).mpr (minpoly.aeval _ _)⟩
  have h₀ : β.val ≠ 0 := by
    change x ≠ 0
    intro h
    simp [h] at hx
    linarith
  have hn := Rank.nonzero_roots hp h₀
  have hc : Fintype.card (p.rootSet K) = p.natDegree :=
    card_rootSet_eq_natDegree hp.separable Fact.out
  have hsmall (i : p.rootSet K) (h : i ≠ β) : ‖ι i.val‖ ≤ 1 := by
    obtain ⟨σ,e,he,he'⟩ := Rank.send_root hp β i
    have hσ : i.val = σ x := by rw [← he,he']
    rw [hσ]
    exact hh σ (fun h' => h (Subtype.ext (hσ.trans h')))
  unfold conjugateRank at hs
  dsimp only at hs
  split at hs
  · rename_i hS
    obtain ⟨σ,hσ⟩ := hS
    let γ : p.rootSet K := ⟨σ x,rootSet_mapsTo σ.toAlgHom β.property⟩
    obtain ⟨he,q,hq,_⟩ := Rank.salem_rank hp ι β hx hsmall γ hσ
    let a (j : Fin s) := q (Fin.cast hs j)
    let z (j : Fin s) : p.rootSet K :=
      ⟨(a j).val⁻¹,Rank.reciprocal_roots hp ι γ hσ (a j)⟩
    let g : Fin s ⊕ Fin s → p.rootSet K := Sum.elim a z
    have hg : Function.Surjective g := by
      intro i
      obtain ⟨j,hj⟩ := hq i
      let t : Fin s := Fin.cast hs.symm j
      have ht : a t = q j := by simp [a,t]
      rcases hj with hj|hj
      · exact ⟨.inl t, ht.trans (Subtype.ext hj.symm)⟩
      · refine ⟨.inr t, Subtype.ext ?_⟩
        change (a t).val⁻¹ = i.val
        rw [ht,hj]
    have hcard : Fintype.card (p.rootSet K) = Fintype.card (Fin s ⊕ Fin s) := by
      rw [hc,Fintype.card_sum,Fintype.card_fin,hs,← two_mul]
      exact he
    let e := Equiv.ofBijective g (hg.bijective_of_nat_card_le (by simpa [Nat.card_eq_fintype_card] using hcard.ge))
    apply pair_regular w hw.1 _ hd N hn' e _ HM
    · simpa only [Fintype.card_fin] using!
        Sparse.rank_root_pair hp ι β τ ht b heq hf hd e
    · exact fun i => LatticeCases.inverse _ hn w hw (i := z i) (j := a i) rfl
  · split at hs
    · rename_i hunit
      have hprod : (∏ i : p.rootSet K, i.val) ^ 2 = 1 :=
        (Rank.product_unit_iff hp h₀ hi).mpr hunit
      have htor : IsOfFinOrder (∏ i : p.rootSet K, i.val) :=
        isOfFinOrder_iff_pow_eq_one.mpr ⟨2,by decide,hprod⟩
      have hz : ∑ i, w i = 0 := by
        simpa using (hw.2 (fun _ => 1)).mpr (by simpa using htor)
      have hcard : Fintype.card (p.rootSet K) = s+1 := by
        rw [hc,hs,Nat.sub_add_cancel hp.natDegree_pos]
      let e : Fin s ⊕ Unit ≃ p.rootSet K := Fintype.equivOfCardEq (by simp [hcard])
      apply product_regular w hw.1 _ hd N hn' e hz HF
      simpa only [Fintype.card_sum,Fintype.card_fin,Fintype.card_unit] using!
        Sparse.rank_root_fixed hp ι β τ ht b heq hf hd e
    · let e := (Fintype.equivFinOfCardEq (hc.trans hs.symm)).symm
      apply free_regular w hw.1 _ hd N hn' e HM
      simpa only [Fintype.card_fin] using! Sparse.rank_root_free hp ι β τ ht b heq hf hd e

end RPH.Coeff
