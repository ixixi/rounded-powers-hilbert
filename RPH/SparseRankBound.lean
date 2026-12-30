module

public import RPH.SparseScalar
public import RPH.SparseSpan
public import RPH.SparseMu

@[expose] public section


/-! Counting independent parameters at a point of rank drop. -/
noncomputable section
open scoped Classical
open Finset IntermediateField
namespace RPH.Sparse
variable {I K : Type} [Field K] [Algebra ℂ K] {J d N : ℕ}

abbrev generated (t : Finset K) := adjoin ℂ (↑t : Set K)

theorem enlarge {t u : Finset K} (ht : t ⊆ u) {x : K} (hx : IsAlgebraic (generated t) x) :
    IsAlgebraic (generated u) x := by
  rw [generated,isAlgebraic_adjoin_iff] at hx ⊢
  exact IsAlgebraic.tower_top_of_subalgebra_le (Algebra.adjoin_mono ht) hx

theorem enlarge_mem (t : Finset K) {x : K} (hx : x ∈ t) :
    IsAlgebraic (generated t) x :=
  isAlgebraic_algebraMap (⟨_,subset_adjoin _ _ hx⟩ : generated t)

theorem extra (Y : I → K) (t : Finset K) (S : Finset I) {i : I}
    (h : i ∉ S → IsAlgebraic (generated t) (Y i)) :
    IsAlgebraic (generated (t ∪ S.image Y)) (Y i) := by
  by_cases hi : i ∈ S
  · exact enlarge_mem _ (mem_union_right _ (mem_image_of_mem Y hi))
  · exact enlarge subset_union_left (h hi)

variable [Fintype I]

theorem determined (Y : I → K) (hp : ∏ i, Y i = 1) (t : Finset K)
    (a : I) (h : ∀ i, i ≠ a → IsAlgebraic (generated t) (Y i)) :
    ∀ i, IsAlgebraic (generated t) (Y i) := by
  intro i
  by_cases hi : i = a
  · subst i
    have he : Y a = (∏ j ∈ univ.erase a, Y j)⁻¹ :=
      eq_inv_of_mul_eq_one_right ((univ.prod_erase_mul Y (mem_univ a)).trans hp)
    rw [he]
    apply IsAlgebraic.inv
    rw [← mem_algebraicClosure_iff]
    exact (algebraicClosure _ _).prod_mem fun j hj =>
      mem_algebraicClosure_iff.mpr (h j (mem_erase.mp hj).1)
  exact h i hi

omit [Fintype I] in
theorem rank_bound (hn : 0 < N) (A B : Fin J → I → Fin d → ℂ)
    (Y : I → K) (T : Finset I) (L : Fin d → K) (hl : ∃ j, L j = 1)
    (μ : K) (hm : ∀ D : IntermediateField ℂ K, (∀ j, L j ∈ D) → IsAlgebraic D μ)
    (hr : ∀ i ∈ T, (∑ j, L j * evalJac N A B Y i j) = μ) :
    ∃ (t : Finset K) (S : Finset I), S ⊆ T ∧ t.card + rI (mixedV A B) S + 1 ≤ d ∧
      ∀ i ∈ T, i ∉ S → IsAlgebraic (generated t) (Y i) := by
  let S := T.filter (fun i => ∀ v ∈ mixedV A B i, lin L v = 0)
  have hs : ∀ i ∈ S, ∀ v ∈ mixedV A B i, lin L v = 0 :=
    fun _ hi => (mem_filter.mp hi).2
  obtain ⟨t,ht,hL⟩ := projective_span (mixedV A B) S L hl hs
  refine ⟨t,S,filter_subset _ _,ht,fun i hi hS => ?_⟩
  by_contra h
  exact hS (mem_filter.mpr ⟨hi,mixed_annihilates L A B i
    (scalar_coordinates _ L hL hn A B Y μ (hm _ hL) i (hr i hi) h)⟩)

omit [Algebra ℂ K] in
theorem normalized_eq (L : Fin d → K) (k : Fin d) (x : Fin d → K) :
    ∑ j, ((L k)⁻¹ * L j) * x j = (L k)⁻¹ * ∑ j, L j * x j := by
  simp only [mul_sum,mul_assoc]

/-- The columns may be restricted to any subfamily containing enough
independent coordinates, in particular after deleting one index. -/
theorem free_rank (hn : 0 < N) (A B : Fin J → I → Fin d → ℂ)
    (hf : rI (mixedV A B) univ = d)
    (hr : ∀ S : Finset I, S ≠ univ → S.card + d < Fintype.card I + rI (mixedV A B) S)
    (Y : I → K) (T : Finset I)
    (hy : ∀ t : Finset K, (∀ i ∈ T, IsAlgebraic (generated t) (Y i)) →
      Fintype.card I - 1 ≤ t.card)
    (L : Fin d → K) (hL : ∀ i ∈ T, (∑ j, L j * evalJac N A B Y i j) = 0) :
    ∀ j, L j = 0 := by
  intro k
  by_contra hk
  let x (j) := (L k)⁻¹ * L j
  have hx (i) (hi : i ∈ T) : (∑ j, x j * evalJac N A B Y i j) = 0 := by
    unfold x
    rw [normalized_eq,hL i hi,mul_zero]
  obtain ⟨t,S,_,ht,he⟩ := rank_bound hn A B Y T x ⟨k,inv_mul_cancel₀ hk⟩ 0
    (fun _ _ => isAlgebraic_zero) hx
  have hs : S ≠ univ := by rintro rfl; omega
  have hc := hy (t ∪ S.image Y) fun i hi => extra Y t S (he i hi)
  have hb : (t ∪ S.image Y).card ≤ t.card + S.card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have := hr S hs
  omega

theorem common_value (D : IntermediateField ℂ K) (L : Fin d → K) (hL : ∀ j, L j ∈ D)
    (N : ℕ) (A : Fin J → I → Fin d → ℂ)
    (hi : 0 < Fintype.card I) (Y : I → K) (hy : ∏ i, Y i = 1) (μ : K)
    (hr : ∀ i, (∑ j, L j * evalJac N A 0 Y i j) = μ) : IsAlgebraic D μ := by
  let e := (Fintype.equivFin I).symm
  choose p hp using plus_polynomial D L hL N A Y
  apply product_mu_algebraic D hi (Y ∘ e) _ μ (p ∘ e)
  · intro i
    exact (hp (e i)).trans (hr (e i))
  exact (e.prod_comp Y).trans hy

/-- On a product slice the gradients are tested modulo the constant row. -/
theorem constrained_rank (hn : 0 < N) (A : Fin J → I → Fin d → ℂ)
    (hd : d + 1 < Fintype.card I) (hf : rI (fixedV A) univ = d)
    (hr : ∀ S : Finset I, S ≠ univ → S.card + d < Fintype.card I + rI (fixedV A) S)
    (Y : I → K) (hp : ∏ i, Y i = 1) (hy : Enough (Fintype.card I - 2) Y)
    (L : Fin d → K) (μ : K) (hL : ∀ i, (∑ j, L j * evalJac N A 0 Y i j) = μ) :
    ∀ j, L j = 0 := by
  intro k
  by_contra hk
  let x (j) := (L k)⁻¹ * L j
  have hx (i) : (∑ j, x j * evalJac N A 0 Y i j) = (L k)⁻¹ * μ := by
    unfold x
    rw [normalized_eq,hL]
  obtain ⟨t,S,_,ht,he⟩ := rank_bound hn A 0 Y univ x ⟨k,inv_mul_cancel₀ hk⟩ _
    (fun D h => common_value D _ h N A (by omega) Y hp _ hx) (fun i _ => hx i)
  rw [mixed_fixed] at ht
  have hs : S ≠ univ := by rintro rfl; omega
  have := hr S hs
  by_cases hz : S.Nonempty
  · obtain ⟨a,ha⟩ := hz
    let U := S.erase a
    have hs' : U.card + 1 = S.card := card_erase_add_one ha
    have hb : (t ∪ U.image Y).card ≤ t.card + U.card :=
      (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    have hc := hy (t ∪ U.image Y) (determined Y hp _ a (by
      intro i hi
      apply extra
      exact fun h => he i (mem_univ _) (fun h' => h (mem_erase.mpr ⟨hi,h'⟩))))
    omega
  · have hc := hy t fun i => he i (mem_univ _) (fun h => hz ⟨i,h⟩)
    omega

end RPH.Sparse
