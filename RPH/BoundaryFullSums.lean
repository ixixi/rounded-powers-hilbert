module

public import RPH.Dominance
public import RPH.LatticeCases

@[expose] public section


/-! Endpoint dominance of conjugate power sums. We only use algebraic
independence here, including the endpoint where the generic fibre
need not be geometrically integral. -/
noncomputable section
open scoped Classical
open Finset
namespace RPH.BoundaryFull
open Coordinate Newton Survivors CharacterChange StandardSums
variable {ι : Type} [Fintype ι] {s d : ℕ}

theorem map_sums (φ : F s ≃ₐ[ℂ] F s) (x y : ι → F s)
    (h : ∀ i, φ (x i) = y i)
    (hx : AlgebraicIndependent ℂ (sums d x)) : AlgebraicIndependent ℂ (sums d y) := by
  have hφ : φ ∘ sums d x = sums d y := by
    funext j
    rw [Function.comp_apply,sums,sums,map_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [map_pow,h])
  rw [← hφ]
  exact hx.map' (f := φ.toAlgHom) φ.injective

theorem free_sums (v : ι → Fin s → ℤ) (b : ι → ℂ) (hb : ∀ i, b i ≠ 0)
    (hs : ⊤ ≤ Submodule.span ℤ (Set.range v)) (hc : Fintype.card ι = s)
    {u N : ℕ} (hu : 0 < u) (hN : 0 < N)
    (hd : d ≤ s) : AlgebraicIndependent ℂ (sums d (term v b u N)) := by
  let e := (Fintype.equivFinOfCardEq hc).symm
  have hw : ⊤ ≤ Submodule.span ℤ (Set.range (v ∘ e)) := by
    rwa [e.surjective.range_comp]
  obtain ⟨φ,hφ⟩ := translated_power _ hw (b ∘ e) (fun i => hb _) u N hu hN
  rw [← reindex _ e]
  exact map_sums φ (free s (N*u)) _ hφ (independent_of_le
    (Newton.same_algebra (free s (N*u)) d).ge (Dominance.dom_free (Nat.mul_pos hN hu) hd))

theorem paired_sums (v : ι → Fin s → ℤ) (b : ι → ℂ) (hb : ∀ i, b i ≠ 0)
    (hs : ⊤ ≤ Submodule.span ℤ (Set.range v))
    (e : Fin s ⊕ Fin s ≃ ι)
    (hv : ∀ i, v (e (.inr i)) = -v (e (.inl i)))
    (hc : ∀ i, b (e (.inr i)) = (b (e (.inl i)))⁻¹)
    {u N : ℕ} (hu : 0 < u) (hN : 0 < N)
    (hd : d ≤ s) : AlgebraicIndependent ℂ (sums d (term v b u N)) := by
  let w := fun i => v (e (.inl i))
  have hw : ⊤ ≤ Submodule.span ℤ (Set.range w) := by
    apply hs.trans
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨i,rfl⟩ := e.surjective i
    cases i with
    | inl i => exact Submodule.subset_span ⟨i,rfl⟩
    | inr i => rw [hv]; exact Submodule.neg_mem _ (Submodule.subset_span ⟨i,rfl⟩)
  obtain ⟨φ,hφ⟩ := translated_power _ hw (fun i => b (e (.inl i)))
    (fun i => hb _) u N hu hN
  have h₀ (i) : free s (N*u) i ≠ 0 := pow_ne_zero _ (coord_ne _)
  let y := free s (N*u)
  let x : Fin s ⊕ Fin s → F s := Sum.elim y (fun i => (y i)⁻¹)
  have he : sums d x = first d (Reciprocal.pair y) := by
    funext i
    rw [sums, Fintype.sum_sum_type,first,Reciprocal.pair,Finset.sum_add_distrib]
    simp [x,inv_pow]
  rw [← reindex _ e]
  have hi : AlgebraicIndependent ℂ (first d (Reciprocal.pair y)) :=
    independent_of_le (Reciprocal.same_algebra y h₀ d).ge
      (independent_of_le (Newton.same_algebra (Reciprocal.sides y) d).ge
        (Dominance.dom_pair (Nat.mul_pos hN hu) hd))
  refine map_sums φ x _ ?_ (he ▸ hi)
  intro a
  cases a with
  | inl i => exact hφ i
  | inr i =>
    change φ ((coord i ^ (N*u))⁻¹) = term v b u N (e (.inr i))
    rw [map_inv₀,hφ,term,hc,hv,smul_neg]
    simp [w,character,map_inv₀, zpow_neg,Finset.prod_inv_distrib,mul_comm]


theorem fixed_sums (v : ι → Fin s → ℤ) (b : ι → ℂ) (hb : ∀ i, b i ≠ 0)
    (hs : ⊤ ≤ Submodule.span ℤ (Set.range v)) (hc : Fintype.card ι = s + 1)
    (hv : ∑ i, v i = 0)
    {u N : ℕ} (hu : 0 < u) (hN : 0 < N)
    (hd : d ≤ s) : AlgebraicIndependent ℂ (sums d (term v b u N)) := by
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
  let C := ∏ i, b i
  obtain ⟨φ,hφ⟩ := translated_power _ hw (fun i => b (e (.inl i)))
    (fun i => hb _) u N hu hN
  let y := term v b u N ∘ e
  have hy : (∏ i, y i) = algebraMap ℂ (F s) C :=
    (e.prod_comp _).trans (term_product v b hv u N)
  have hφ' (i : Fin s) : φ (free s (N*u) i) = y (.inl i) := hφ i
  have hny : (∏ i, y (.inl i)) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => by
    rw [← hφ']
    exact (map_ne_zero_iff _ φ.injective).mpr (pow_ne_zero _ (coord_ne _))
  rw [← reindex _ e]
  refine map_sums φ (product s (N*u) C) _ ?_
    (independent_of_le (Newton.same_algebra (product s (N*u) C) d).ge
      (Dominance.dom_product (Nat.mul_pos hN hu) hd C))
  rintro (i|⟨⟩)
  · exact hφ' i
  · change φ (algebraMap ℂ (F s) C / ∏ i, free s (N*u) i) = y (.inr ())
    rw [map_div₀,φ.commutes,map_prod φ,product_last y hy hny]
    simp_rw [hφ']

open Polynomial
variable {K : Type} [Field K]

/-- The same lattice and the same scalings as in the pullback formula,
for every positive power and the full list of s coordinates. -/
theorem lattice_sums [NumberField K] [IsGalois ℚ K] (ι : K →ₐ[ℚ] ℂ) {x : K}
    (hx : 1 < ‖ι x‖) (hi : IsIntegral ℤ x)
    (hh : ∀ σ : K ≃ₐ[ℚ] K, σ x ≠ x → ‖ι (σ x)‖ ≤ 1)
    (hs : s = conjugateRank ι x) (hd : d ≤ s)
    (w : (minpoly ℚ x).rootSet K → Fin s → ℤ) (hw : Lattice (fun i => i.val) w)
    (r : ℕ) {u N : ℕ} (hu : 0 < u) (hN : 0 < N) :
    AlgebraicIndependent ℂ (sums d (term w (fun i => ι (i.val ^ r)) u N)) := by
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
  let b := fun i : p.rootSet K => ι (i.val ^ r)
  have hb (i : p.rootSet K) : b i ≠ 0 :=
    (map_ne_zero_iff _ ι.injective).mpr (pow_ne_zero _ (hn i))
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
    apply paired_sums w b hb hw.1 e _ _ hu hN hd
    · exact fun i => LatticeCases.inverse _ hn w hw (i := z i) (j := a i) rfl
    · intro i
      change ι ((a i).val⁻¹ ^ r) = (ι ((a i).val ^ r))⁻¹
      rw [inv_pow,map_inv₀]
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
      exact fixed_sums w b hb hw.1 hcard hz hu hN hd
    · exact free_sums w b hb hw.1 (hc.trans hs.symm) hu hN hd

end RPH.BoundaryFull
