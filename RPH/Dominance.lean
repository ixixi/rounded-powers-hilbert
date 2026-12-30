module

public import RPH.StandardSums
public import RPH.Groups

@[expose] public section


/-! All three coefficient maps are dominant. The full coefficient field
has a finite set of algebraic generators for the ambient function field,
so its s listed coefficients are algebraically independent. -/
noncomputable section
open scoped Classical
open Polynomial IntermediateField Finset
namespace RPH.Dominance
open Newton StandardSums Coordinate

variable {s d N : ℕ} {I : Type} [Fintype I]

theorem vieta (v : I → F s) :
    Groups.monicFamily (first (Fintype.card I) (E v)) =
      ∏ i, (X + C (v i)) := by
  have h : Groups.monicFamily (fun i : Fin (Fintype.card I) =>
      MvPolynomial.esymm I ℂ (i.val+1)) =
      ∏ i : I, (X + C (MvPolynomial.X i)) := by
    rw [MvPolynomial.prod_C_add_X_eq_sum_esymm,Finset.sum_range_succ',
      ← Fin.sum_univ_eq_sum_range, add_comm]
    simp [Groups.monicFamily,MvPolynomial.esymm_zero]
  have H := congrArg (Polynomial.map (MvPolynomial.aeval (R := ℂ) v).toRingHom) h
  simp only [Groups.monic_map,Polynomial.map_prod, Polynomial.map_add,Polynomial.map_C,
    Polynomial.map_X,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,MvPolynomial.aeval_X] at H
  exact H

theorem algebraic (T : IntermediateField ℂ (F s)) (v : I → F s)
    (h : ∀ i : Fin (Fintype.card I), E v (i.val+1) ∈ T) (i : I) :
    IsAlgebraic T (v i) := by
  let w : Fin (Fintype.card I) → T := fun j => ⟨E v (j.val+1),h j⟩
  have he : (Groups.monicFamily w).map (algebraMap T (F s)) = ∏ i, (X+C (v i)) := by
    rw [Groups.monic_map]
    exact vieta v
  have ha : IsAlgebraic T (-v i) := by
    refine ⟨Groups.monicFamily w,?_,?_⟩
    · intro h₀
      rw [h₀,Polynomial.map_zero] at he
      exact (Finset.prod_ne_zero_iff.mpr fun j _ => (monic_X_add_C (v j)).ne_zero) he.symm
    · rw [← eval_map_algebraMap,he,eval_prod]
      exact prod_eq_zero (mem_univ i) (by simp)
  have hh := neg_mem (mem_algebraicClosure_iff.mpr ha)
  rw [neg_neg] at hh
  exact mem_algebraicClosure_iff.mp hh

def coeffs (s : ℕ) (v : I → F s) := adjoin ℂ (Set.range (first s (E v)))

theorem algebraic_of_card (v : I → F s) (hc : Fintype.card I ≤ s) (i : I) :
    IsAlgebraic (coeffs s v) (v i) := by
  apply algebraic
  intro j
  exact subset_adjoin _ _ ⟨Fin.castLE hc j,rfl⟩

theorem all_independent (v : I → F s)
    (h : ∀ i : Fin s, IsAlgebraic (coeffs s v) (coord i)) :
    AlgebraicIndependent ℂ (first s (E v)) := by
  let T := coeffs s v
  let L := (algebraicClosure T (F s)).restrictScalars ℂ
  have ht : Algebra.IsAlgebraic T (F s) :=
    ⟨fun x => mem_algebraicClosure_iff.mp
      (contains_all L (fun i => mem_algebraicClosure_iff.mpr (h i)) x)⟩
  have h' := IntermediateField.isAlgebraic_adjoin_iff_top.mp ht
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite
    ℂ (first s (E v)) (coord_indep s).cardinalMk_le_trdeg).1

theorem first_independent (v : I → F s)
    (h : ∀ i : Fin s, IsAlgebraic (coeffs s v) (coord i)) (hd : d ≤ s) :
    AlgebraicIndependent ℂ (first d (E v)) :=
  (all_independent v h).comp (Fin.castLE hd) (Fin.castLE_injective hd)

theorem dom_free (hN : 0 < N) (hd : d ≤ s) :
    AlgebraicIndependent ℂ (first d (E (free s N))) := by
  apply first_independent _ _ hd
  intro i
  exact isAlgebraic_iff_isIntegral.mpr (IsIntegral.of_pow hN
    (isAlgebraic_iff_isIntegral.mp (algebraic_of_card (free s N) (Fintype.card_fin s).le i)))

theorem top_coefficient (v : I → F s) :
    E v (Fintype.card I) = ∏ i, v i := by
  unfold E MvPolynomial.esymm
  rw [← Finset.card_univ,powersetCard_self]
  simp

theorem product_coefficient (s N : ℕ) (c : ℂ) :
    ∏ i, product s N c i = algebraMap ℂ (F s) c := by
  have hn : (∏ i, free s N i) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (coord_ne _)
  rw [Fintype.prod_sum_type]
  simp [product]
  rw [mul_div_cancel₀ _ hn]

theorem dom_product (hN : 0 < N) (hd : d ≤ s) (c : ℂ) :
    AlgebraicIndependent ℂ (first d (E (product s N c))) := by
  let v := product s N c
  have hc : Fintype.card (Fin s ⊕ Unit) = s+1 := by simp
  apply first_independent _ _ hd
  intro i
  apply isAlgebraic_iff_isIntegral.mpr
  apply IsIntegral.of_pow hN
  apply isAlgebraic_iff_isIntegral.mp
  change IsAlgebraic (coeffs s v) (v (.inl i))
  apply algebraic
  intro j
  by_cases h : j.val < s
  · exact subset_adjoin _ _ ⟨⟨j.val,h⟩,rfl⟩
  have he : j.val+1 = Fintype.card (Fin s ⊕ Unit) := by omega
  rw [he,top_coefficient,product_coefficient]
  exact (coeffs s v).algebraMap_mem c

theorem pair_root {T : IntermediateField ℂ (F s)} (x : F s) (hx : x ≠ 0)
    (h : IsAlgebraic T (x + x⁻¹)) : IsAlgebraic T x := by
  let L := algebraicClosure T (F s)
  let y : L := ⟨x+x⁻¹,mem_algebraicClosure_iff.mpr h⟩
  have ha : IsAlgebraic L x := by
    refine ⟨X^2 - C y * X + 1,?_,?_⟩
    · intro h₀
      have H := congrArg (eval (0 : L)) h₀
      simp at H
    · rw [map_add,map_sub,map_mul,map_pow,aeval_X,aeval_C,map_one]
      change x ^ 2 - (x+x⁻¹) * x + 1 = 0
      rw [add_mul,inv_mul_cancel₀ hx]
      ring
  exact ha.restrictScalars T

theorem dom_pair (hN : 0 < N) (hd : d ≤ s) :
    AlgebraicIndependent ℂ (first d (E (Reciprocal.sides (free s N)))) := by
  apply first_independent _ _ hd
  intro i
  have h := algebraic_of_card (Reciprocal.sides (free s N)) (Fintype.card_fin s).le i
  exact isAlgebraic_iff_isIntegral.mpr (IsIntegral.of_pow hN (isAlgebraic_iff_isIntegral.mp
    (pair_root (free s N i) (pow_ne_zero _ (coord_ne _)) h)))

end RPH.Dominance
