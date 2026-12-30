module

public import RPH.SparseSums
public import RPH.LatticeCases

@[expose] public section


/-! Identification of the three coordinate systems for sparse power maps. -/
noncomputable section
open scoped Classical
open Finset Polynomial
namespace RPH.Sparse
open Coordinate Survivors CharacterChange
variable {s d : ℕ} {ι : Type} [Fintype ι]

def PairRegular : Prop := ∀ {s d : ℕ} (E : Fin d → ℕ), (∀ j, 0 < E j) →
  Function.Injective E → d < s → ∀ A : Fin d → Fin s → ℂ, (∀ j i, A j i ≠ 0) →
    ∀ B : Fin d → Fin s → ℂ,
    RegularMap (fun j => ∑ i, (algebraMap ℂ (F s) (A j i) * (coord i ^ E j) +
      algebraMap ℂ (F s) (B j i) * ((coord i)⁻¹ ^ E j)))

def ProductRegular : Prop := ∀ {s d : ℕ} (E : Fin d → ℕ), (∀ j, 0 < E j) →
  Function.Injective E → d < s → ∀ A : Fin d → Fin s → ℂ, (∀ j i, A j i ≠ 0) →
    ∀ C : Fin d → ℂ, (∀ j, C j ≠ 0) →
    RegularMap (fun j => (∑ i, algebraMap ℂ (F s) (A j i) * (coord i ^ E j)) +
      algebraMap ℂ (F s) (C j) * ((∏ i, coord i)⁻¹ ^ E j))

theorem character_transform (w : Fin s → Fin s → ℤ)
    (hw : ⊤ ≤ Submodule.span ℤ (Set.range w)) :
    ∃ φ : F s ≃ₐ[ℂ] F s, ∀ i, φ (coord i) = character 1 (w i) := by
  obtain ⟨φ,hφ⟩ := scaled_equiv w hw (fun _ => 1) (fun _ => one_ne_zero)
  exact ⟨φ,by simpa using hφ⟩

theorem powerSum_reindex (w : ι → Fin s → ℤ) (E : Fin d → ℕ) (A : Fin d → ι → ℂ)
    {κ : Type} [Fintype κ] (e : κ ≃ ι) :
    powerSum (w ∘ e) E (fun j => A j ∘ e) = powerSum w E A := by
  funext j
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

section
variable (v : ι → Fin s → ℤ) (hs : ⊤ ≤ Submodule.span ℤ (Set.range v))
    (E : Fin d → ℕ) (he : ∀ j, 0 < E j) (hi : Function.Injective E) (hd : d < s)
    (A : Fin d → ι → ℂ) (ha : ∀ j i, A j i ≠ 0)
include hs he hi hd ha

theorem free_regular (hc : Fintype.card ι = s) (H : PairRegular) :
    RegularMap (powerSum v E A) := by
  let e := (Fintype.equivFinOfCardEq hc).symm
  have hw : ⊤ ≤ Submodule.span ℤ (Set.range (v ∘ e)) := by
    rwa [e.surjective.range_comp]
  obtain ⟨φ,hφ⟩ := character_transform _ hw
  rw [← powerSum_reindex _ _ _ e]
  have h := regular φ _ (H E he hi hd (fun j i => A j (e i))
    (fun j i => ha _ _) (fun _ _ => 0))
  unfold powerSum
  simpa only [Function.comp_def, map_sum, map_mul, AlgEquiv.commutes,
    map_pow, map_zero, zero_mul, add_zero, hφ] using h

theorem pair_regular (e : Fin s ⊕ Fin s ≃ ι)
    (hv : ∀ i, v (e (.inr i)) = -v (e (.inl i))) (H : PairRegular) :
    RegularMap (powerSum v E A) := by
  let w := fun i => v (e (.inl i))
  have hw : ⊤ ≤ Submodule.span ℤ (Set.range w) := by
    apply hs.trans
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨i,rfl⟩ := e.surjective i
    cases i with
    | inl i => exact Submodule.subset_span ⟨i,rfl⟩
    | inr i => rw [hv]; exact Submodule.neg_mem _ (Submodule.subset_span ⟨i,rfl⟩)
  obtain ⟨φ,hφ⟩ := character_transform _ hw
  rw [← powerSum_reindex _ _ _ e]
  have h := regular φ _ (H E he hi hd (fun j i => A j (e (.inl i)))
    (fun j i => ha _ _) (fun j i => A j (e (.inr i))))
  have neg (v : Fin s → ℤ) : character 1 (-v) = (character 1 v)⁻¹ := by
    simp [character, zpow_neg, prod_inv_distrib]
  unfold powerSum
  simpa only [Function.comp_def, map_sum, map_mul, AlgEquiv.commutes,
    map_pow, map_add, map_inv₀, hφ, w, Fintype.sum_sum_type, hv, neg,
    sum_add_distrib] using h

theorem product_regular (hc : Fintype.card ι = s + 1) (hv : ∑ i, v i = 0)
    (H : ProductRegular) : RegularMap (powerSum v E A) := by
  let e : Fin s ⊕ Unit ≃ ι := Fintype.equivOfCardEq (by simp [hc])
  let w := fun i => v (e (.inl i))
  have hw : ⊤ ≤ Submodule.span ℤ (Set.range w) := by
    apply hs.trans
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨i,rfl⟩ := e.surjective i
    cases i with
    | inl i => exact Submodule.subset_span ⟨i,rfl⟩
    | inr i =>
      have H : ∑ i, v (e i) = 0 := (e.sum_comp v).trans hv
      rw [Fintype.sum_sum_type] at H
      simp only [Fintype.sum_unique] at H
      have hi : v (e (.inr i)) = -∑ j, w j := by
        cases i
        exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact H)
      rw [hi]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ (fun i _ => Submodule.subset_span ⟨i,rfl⟩))
  have heq : ∑ i, v (e i) = 0 := (e.sum_comp v).trans hv
  rw [Fintype.sum_sum_type] at heq
  simp only [Fintype.sum_unique] at heq
  have hu : v (e (.inr ())) = -∑ j, w j :=
    eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact heq)
  obtain ⟨φ,hφ⟩ := character_transform _ hw
  have hv' (t : Finset (Fin s)) :
      ∏ i ∈ t, character 1 (w i) = character 1 (∑ i ∈ t, w i) := by
    induction t using Finset.induction_on with
    | empty => simp [expansion]
    | @insert i t hi ih => rw [prod_insert hi,sum_insert hi,ih,add]
  have hl : character 1 (v (e (.inr ()))) = (∏ i, character 1 (w i))⁻¹ := by
    rw [hu,hv']
    simp [character, zpow_neg, prod_inv_distrib]
  have h := regular φ _ (H E he hi hd (fun j i => A j (e (.inl i)))
    (fun j i => ha _ _) (fun j => A j (e (.inr ()))) (fun j => ha _ _))
  rw [← powerSum_reindex _ _ _ e]
  unfold powerSum
  simpa only [Function.comp_def, map_sum, map_mul, AlgEquiv.commutes,
    map_pow, map_add, map_inv₀, map_prod, hφ, Fintype.sum_sum_type, Fintype.sum_unique,
    hl] using h
end

theorem standard_regular {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (HP : PairRegular) (HT : ProductRegular) (ι : K →ₐ[ℚ] ℂ) {x : K}
    (hx : 1 < ‖ι x‖) (hi : IsIntegral ℤ x)
    (hh : ∀ σ : K ≃ₐ[ℚ] K, σ x ≠ x → ‖ι (σ x)‖ ≤ 1)
    (hs : s = conjugateRank ι x)
    (w : (minpoly ℚ x).rootSet K → Fin s → ℤ) (hw : Lattice (fun γ => γ.val) w)
    (E : Fin d → ℕ) (he' : ∀ j, 0 < E j) (hinj : Function.Injective E) (hd : d < s)
    (A : Fin d → (minpoly ℚ x).rootSet K → ℂ) (ha : ∀ j i, A j i ≠ 0) :
    RegularMap (powerSum w E A) := by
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
    apply pair_regular w hw.1 E he' hinj hd A ha e _ HP
    exact fun i => LatticeCases.inverse _ hn w hw (i := z i) (j := a i) rfl
  · split at hs
    · rename_i hunit
      have hprod : (∏ i : p.rootSet K, i.val) ^ 2 = 1 :=
        (Rank.product_unit_iff hp h₀ hi).mpr hunit
      have ht : IsOfFinOrder (∏ i : p.rootSet K, i.val) :=
        isOfFinOrder_iff_pow_eq_one.mpr ⟨2,by decide,hprod⟩
      have hz : ∑ i, w i = 0 := by
        simpa using (hw.2 (fun _ => 1)).mpr (by simpa using ht)
      have hcard : Fintype.card (p.rootSet K) = s+1 := by
        rw [hc,hs,Nat.sub_add_cancel hp.natDegree_pos]
      exact product_regular w hw.1 E he' hinj hd A ha hcard hz HT
    · exact free_regular w hw.1 E he' hinj hd A ha (hc.trans hs.symm) HP

end RPH.Sparse
