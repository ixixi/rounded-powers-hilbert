module

public import RPH.Resolvent

@[expose] public section


/-! Bounded integer labels for orderings and their subsets, simultaneously
in the generic and the specialized fields. -/
noncomputable section
open Polynomial Equiv
open scoped Classical
namespace RPH.Labels
variable {K L α ι : Type} [Field K] [Field L] [Fintype α] [Fintype ι]

def collisions (p : ι → K[X]) (B : ℕ) : Finset ℕ :=
  Finset.univ.biUnion fun i : ι × ι =>
    (Finset.range B).filter fun t => (t : K) ∈ (p i.1 - p i.2).roots

theorem collision_bound [CharZero K] (p : ι → K[X]) {d : ℕ}
    (h : ∀ i, (p i).natDegree ≤ d) (B : ℕ) :
    (collisions p B).card ≤ (Fintype.card ι)^2 * d := by
  rw [pow_two, ← Fintype.card_prod, ← Finset.card_univ]
  apply Finset.card_biUnion_le_card_mul
  rintro ⟨i,j⟩ _
  let A := (Finset.range B).filter fun t : ℕ => (t : K) ∈ (p i - p j).roots
  change A.card ≤ d
  rw [← Finset.card_image_of_injective _ (Nat.cast_injective (R := K))]
  have hs : A.image Nat.cast ⊆ (p i - p j).roots.toFinset := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr (Finset.mem_filter.mp ht).2
  exact (Finset.card_le_card hs).trans (Multiset.toFinset_card_le _ |>.trans
    ((card_roots' _).trans ((natDegree_sub_le ..).trans (max_le (h _) (h _)))))

theorem separates {p : ι → K[X]} (hi : Function.Injective p) {t B : ℕ} (ht : t < B)
    (hn : t ∉ collisions p B) : Function.Injective (fun i => (p i).eval (t : K)) := by
  intro i j he
  by_contra h
  apply hn
  apply Finset.mem_biUnion.mpr
  refine ⟨(i,j),Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, ?_⟩⟩
  exact (mem_roots (sub_ne_zero.mpr (hi.ne h))).mpr
    (show eval (t : K) (p i - p j) = 0 by rw [eval_sub, sub_eq_zero]; exact he)

def bound (n d : ℕ) := n^2 * d + n^2 * d

theorem separate_both [CharZero K] [CharZero L] {p : ι → K[X]} {q : ι → L[X]} {d : ℕ}
    (hi : Function.Injective p) (hj : Function.Injective q)
    (hp : ∀ i, (p i).natDegree ≤ d) (hq : ∀ i, (q i).natDegree ≤ d) :
    ∃ t : ℕ, t ≤ bound (Fintype.card ι) d ∧
      Function.Injective (fun i => (p i).eval (t : K)) ∧
      Function.Injective (fun i => (q i).eval (t : L)) := by
  let B := bound (Fintype.card ι) d + 1
  have h : (collisions p B ∪ collisions q B).card < (Finset.range B).card := by
    rw [Finset.card_range]
    exact lt_of_le_of_lt ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (collision_bound p hp B) (collision_bound q hq B))) (Nat.lt_succ_self _)
  obtain ⟨t,ht,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  have ht' := Finset.mem_range.mp ht
  exact ⟨t,Nat.le_of_lt_succ ht',separates hi ht' (fun h => hn (Finset.mem_union_left _ h)),
    separates hj ht' (fun h => hn (Finset.mem_union_right _ h))⟩

def orderPoly (x : α → K) (σ : Perm α) : K[X] :=
  ∑ i : α, monomial ((Fintype.equivFin α) i).val (x (σ i))

theorem order_coeff (x : α → K) (σ : Perm α) (i : α) :
    (orderPoly x σ).coeff ((Fintype.equivFin α) i).val = x (σ i) := by
  rw [orderPoly,finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    exact (coeff_monomial.trans (ite_eq_right (fun h =>
      hj ((Fintype.equivFin α).injective (Fin.ext h)))))
  · simp

theorem order_inj {x : α → K} (hi : Function.Injective x) :
    Function.Injective (orderPoly x) := by
  intro σ τ h
  ext i
  apply hi
  rw [← order_coeff x σ i, h, order_coeff]

theorem order_degree (x : α → K) (σ : Perm α) :
    (orderPoly x σ).natDegree ≤ Fintype.card α :=
  natDegree_sum_le_of_forall_le _ _ (fun i _ =>
    (natDegree_monomial_le _).trans ((Fintype.equivFin α) i).isLt.le)

def subsetPoly (v : ι → K) (A : Finset ι) : K[X] := ∏ i ∈ A, (X - C (v i))

omit [Fintype ι] in
theorem subset_test {v : ι → K} (hi : Function.Injective v) (A : Finset ι) (i : ι) :
    (subsetPoly v A).eval (v i) = 0 ↔ i ∈ A := by
  simp only [subsetPoly,eval_prod,eval_sub,eval_X,eval_C,Finset.prod_eq_zero_iff,
    sub_eq_zero, hi.eq_iff]
  simp

omit [Fintype ι] in
theorem subset_inj {v : ι → K} (hi : Function.Injective v) :
    Function.Injective (subsetPoly v) := by
  intro A B h
  ext i
  rw [← subset_test hi, ← subset_test hi B,h]

theorem subset_degree (v : ι → K) (A : Finset ι) :
    (subsetPoly v A).natDegree ≤ Fintype.card ι := by
  rw [subsetPoly,natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (v i))]
  simpa using (Finset.card_le_univ A)

def ordering (x : α → K) (t : ℕ) (σ : Perm α) : K := (orderPoly x σ).eval (t : K)

def label (x : α → K) (t s : ℕ) (A : Finset (Perm α)) : K :=
  (subsetPoly (ordering x t) A).eval (s : K)

theorem bounded_labels [CharZero K] [CharZero L] {x : α → K} {y : α → L}
    (hx : Function.Injective x) (hy : Function.Injective y) :
    ∃ t s : ℕ, t ≤ bound (Fintype.card α).factorial (Fintype.card α) ∧
      s ≤ bound (2^(Fintype.card α).factorial) (Fintype.card α).factorial ∧
      Function.Injective (label x t s) ∧ Function.Injective (label y t s) := by
  obtain ⟨t,ht,h₁,h₂⟩ := separate_both (order_inj hx) (order_inj hy)
    (order_degree _) (order_degree _)
  obtain ⟨s,hs,h₃,h₄⟩ := separate_both (subset_inj h₁) (subset_inj h₂)
    (subset_degree _) (subset_degree _)
  simp only [Fintype.card_finset,Fintype.card_perm] at ht hs
  exact ⟨t,s,ht,hs,h₃,h₄⟩

end RPH.Labels
