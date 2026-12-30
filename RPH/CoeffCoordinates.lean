module

public import RPH.CoeffSums
public import RPH.SparseCoordinates
public import RPH.SparseMixedDefs

@[expose] public section


/-! Changing from the character lattice of the monomials to independent variables. -/
noncomputable section
open scoped Classical
open Finset Polynomial
namespace RPH.Coeff
open Coordinate Survivors CharacterChange Sparse
variable {J s d : ℕ} {ι : Type} [Fintype ι]

def Mixed : Prop := ∀ {s d J : ℕ} (N : ℕ), 0 < N →
  ∀ A B : Fin J → Fin s → Fin d → ℂ, d < s →
    rI (mixedV A B) univ = d →
    (∀ S : Finset (Fin s), S ≠ univ → S.card + d < s + rI (mixedV A B) S) →
    RegularMap (fun a => ∑ i, ∑ j, (algebraMap ℂ (F s) (A j i a) * coord i ^ (N*(j.val+1)) +
      algebraMap ℂ (F s) (B j i a) * (coord i)⁻¹ ^ (N*(j.val+1))))

def Fixed : Prop := ∀ {s d J : ℕ} (N : ℕ), 0 < N →
  ∀ A : Fin J → (Fin s ⊕ Unit) → Fin d → ℂ, d < s →
    rI (fixedV A) univ = d →
    (∀ S : Finset (Fin s ⊕ Unit), S ≠ univ → S.card + d < s+1 + rI (fixedV A) S) →
    RegularMap (fun a => ∑ i, ∑ j, algebraMap ℂ (F s) (A j i a) *
      Sum.elim coord (fun _ => (∏ i : Fin s, coord i)⁻¹) i ^ (N*(j.val+1)))

theorem reindex (w : ι → Fin s → ℤ) (A : Fin J → ι → Fin d → ℂ)
    {κ : Type} [Fintype κ] (e : κ ≃ ι) (N : ℕ) :
    family (w ∘ e) (fun j => A j ∘ e) N = family w A N := by
  funext i
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

section
variable (v : ι → Fin s → ℤ) (hs : ⊤ ≤ Submodule.span ℤ (Set.range v))
    (A : Fin J → ι → Fin d → ℂ) (hd : d < s) (N : ℕ) (hn : 0 < N)
include hs hd hn

theorem free_regular (e : Fin s ≃ ι) (H : Mixed)
    (h : let V := mixedV (fun j i => A j (e i)) 0
         rI V univ = d ∧ ∀ S : Finset (Fin s), S ≠ univ → S.card + d < s + rI V S) :
    RegularMap (family v A N) := by
  have hw : ⊤ ≤ Submodule.span ℤ (Set.range (v ∘ e)) := by
    rwa [e.surjective.range_comp]
  obtain ⟨φ,hφ⟩ := character_transform _ hw
  rw [← reindex _ _ e]
  have h' := Coordinate.regular φ _ (H N hn (fun j i => A j (e i)) 0 hd h.1 h.2)
  unfold family
  simpa only [Function.comp_def, Pi.zero_apply, map_sum, map_mul, AlgEquiv.commutes,
    map_pow, map_zero, zero_mul, add_zero, hφ] using h'

theorem pair_regular (e : Fin s ⊕ Fin s ≃ ι)
    (hv : ∀ i, v (e (.inr i)) = -v (e (.inl i))) (H : Mixed)
    (h : let V := mixedV (fun j i => A j (e (.inl i))) (fun j i => A j (e (.inr i)))
         rI V univ = d ∧ ∀ S : Finset (Fin s), S ≠ univ → S.card + d < s + rI V S) :
    RegularMap (family v A N) := by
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
  rw [← reindex _ _ e]
  have H' := Coordinate.regular φ _ (H N hn (fun j i => A j (e (.inl i)))
    (fun j i => A j (e (.inr i))) hd h.1 h.2)
  have neg (v : Fin s → ℤ) : character 1 (-v) = (character 1 v)⁻¹ := by
    simp [character, zpow_neg, prod_inv_distrib]
  unfold family
  simpa only [Function.comp_def, map_sum, map_mul, AlgEquiv.commutes,
    map_pow, map_add, map_inv₀, hφ, w, Fintype.sum_sum_type, hv, neg,
    sum_add_distrib] using H'

theorem product_regular (e : Fin s ⊕ Unit ≃ ι) (hv : ∑ i, v i = 0) (H : Fixed)
    (h : let V := fixedV (fun j i => A j (e i))
         rI V univ = d ∧ ∀ S : Finset (Fin s ⊕ Unit), S ≠ univ → S.card + d < s+1 + rI V S) :
    RegularMap (family v A N) := by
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
  have H' := Coordinate.regular φ _ (H N hn (fun j i => A j (e i)) hd h.1 h.2)
  rw [← reindex _ _ e]
  unfold family
  simpa only [Function.comp_def, map_sum, map_mul, AlgEquiv.commutes, Sum.elim_inl, Sum.elim_inr,
    map_pow, map_add, map_inv₀, map_prod, hφ, Fintype.sum_sum_type, Fintype.sum_unique, hl] using! H'
end
end RPH.Coeff
