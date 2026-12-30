module

public import RPH.CharacterChange
public import RPH.Reciprocal

@[expose] public section


/-! The three remaining generic-fibre tests involve ordinary coefficients
of the monic polynomials on the free, product and reciprocal tori. -/
noncomputable section
open scoped Classical
open Finset
namespace RPH.StandardSums
open Coordinate Newton Survivors CharacterChange

variable {ι : Type} [Fintype ι] {s d : ℕ}

def free (s N : ℕ) (i : Fin s) : F s := coord i ^ N

def product (s N : ℕ) (C : ℂ) : Fin s ⊕ Unit → F s :=
  Sum.elim (free s N) (fun _ => algebraMap ℂ (F s) C / ∏ i, free s N i)

def FreeTest (s d N : ℕ) := RegularMap (first d (E (free s N)))

def ProductTest (s d N : ℕ) :=
  ∀ C : ℂ, C ≠ 0 → RegularMap (first d (E (product s N C)))

def PairTest (s d N : ℕ) :=
  RegularMap (first d (E (Reciprocal.sides (free s N))))

def term (v : ι → Fin s → ℤ) (b : ι → ℂ) (u N : ℕ) (i : ι) :=
  algebraMap ℂ (F s) (b i) * character N (u • v i)

theorem transport (φ : F s ≃ₐ[ℂ] F s) (x y : ι → F s)
    (h : ∀ i, φ (x i) = y i)
    (hx : RegularMap (sums d x)) : RegularMap (sums d y) := by
  have hφ : φ ∘ sums d x = sums d y := by
    funext j
    rw [Function.comp_apply,sums,sums,map_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [map_pow,h])
  rw [← hφ]
  exact regular φ _ hx

theorem reindex {κ : Type} [Fintype κ] (x : ι → F s) (e : κ ≃ ι) :
    sums d (x ∘ e) = sums d x := by
  funext i
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem free_case (v : ι → Fin s → ℤ) (b : ι → ℂ) (hb : ∀ i, b i ≠ 0)
    (hs : ⊤ ≤ Submodule.span ℤ (Set.range v)) (hc : Fintype.card ι = s)
    {u N : ℕ} (hu : 0 < u) (hN : 0 < N)
    (h : FreeTest s d (N*u)) : RegularMap (sums d (term v b u N)) := by
  let e := (Fintype.equivFinOfCardEq hc).symm
  have hw : ⊤ ≤ Submodule.span ℤ (Set.range (v ∘ e)) := by
    rwa [e.surjective.range_comp]
  obtain ⟨φ,hφ⟩ := translated_power _ hw (b ∘ e) (fun i => hb _) u N hu hN
  rw [← reindex _ e]
  exact transport φ (free s (N*u)) _ hφ ((Newton.regular_iff _ _).mpr h)

theorem pair_case (v : ι → Fin s → ℤ) (b : ι → ℂ) (hb : ∀ i, b i ≠ 0)
    (hs : ⊤ ≤ Submodule.span ℤ (Set.range v))
    (e : Fin s ⊕ Fin s ≃ ι)
    (hv : ∀ i, v (e (.inr i)) = -v (e (.inl i)))
    (hc : ∀ i, b (e (.inr i)) = (b (e (.inl i)))⁻¹)
    {u N : ℕ} (hu : 0 < u) (hN : 0 < N)
    (h : PairTest s d (N*u)) : RegularMap (sums d (term v b u N)) := by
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
  refine transport φ x _ ?_ (he ▸ (Reciprocal.regular_iff y h₀ d).mpr h)
  intro a
  cases a with
  | inl i => exact hφ i
  | inr i =>
    change φ ((coord i ^ (N*u))⁻¹) = term v b u N (e (.inr i))
    rw [map_inv₀,hφ,term,hc,hv,smul_neg]
    simp [w,character,map_inv₀, zpow_neg,Finset.prod_inv_distrib,mul_comm]


theorem product_last (x : Fin s ⊕ Unit → F s) {C : ℂ}
    (hp : ∏ i, x i = algebraMap ℂ (F s) C)
    (hn : ∏ i, x (.inl i) ≠ 0) :
    x (.inr ()) = algebraMap ℂ (F s) C / ∏ i, x (.inl i) := by
  rw [eq_div_iff hn,mul_comm,← hp,Fintype.prod_sum_type]
  simp

theorem term_product (v : ι → Fin s → ℤ) (b : ι → ℂ)
    (hv : ∑ i, v i = 0) (u N : ℕ) :
    ∏ i, term v b u N i = algebraMap ℂ (F s) (∏ i, b i) := by
  have H (t : Finset ι) :
      ∏ i ∈ t, character 1 (v i) = character 1 (∑ i ∈ t, v i) := by
    induction t using Finset.induction_on with
    | empty => simp [expansion]
    | @insert i t hi ih => rw [prod_insert hi,sum_insert hi,ih,add]
  have hterm (i : ι) : character N (u • v i) = (character 1 (v i) ^ N)^u := by
    rw [character_nsmul,power N]
  simp only [term,prod_mul_distrib,map_prod,hterm,Finset.prod_pow,H,hv]
  simp [expansion]

theorem product_case (v : ι → Fin s → ℤ) (b : ι → ℂ) (hb : ∀ i, b i ≠ 0)
    (hs : ⊤ ≤ Submodule.span ℤ (Set.range v)) (hc : Fintype.card ι = s + 1)
    (hv : ∑ i, v i = 0)
    {u N : ℕ} (hu : 0 < u) (hN : 0 < N)
    (h : ProductTest s d (N*u)) : RegularMap (sums d (term v b u N)) := by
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
  have hc₀ : C ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hb i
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
  refine transport φ (product s (N*u) C) _ ?_
    ((Newton.regular_iff _ _).mpr (h C hc₀))
  rintro (i|⟨⟩)
  · exact hφ' i
  · change φ (algebraMap ℂ (F s) C / ∏ i, free s (N*u) i) = y (.inr ())
    rw [map_div₀,φ.commutes,map_prod φ,product_last y hy hny]
    simp_rw [hφ']

end RPH.StandardSums
