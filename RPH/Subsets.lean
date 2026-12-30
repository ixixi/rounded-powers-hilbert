module

public import RPH.Separation
public import Mathlib.FieldTheory.Galois.Infinite

@[expose] public section


/-! The roots of the actual subset product correspond to stable subsets.
Only the comparison of the two ordering torsors and the descent with height
bounds for the symmetric coefficients are needed to use this construction. -/
noncomputable section
open Polynomial Equiv
open scoped Classical
namespace RPH.Labels
variable {K L α : Type} [Field K] [Field L] [Fintype α]

def resolvent (x : α → K) (t s j : ℕ) : K[X] :=
  ∏ A ∈ Finset.univ.filter (fun A : Finset (Perm α) => A.card = j),
    (X - C (label x t s A))

theorem resolvent_monic (x : α → K) (t s j : ℕ) : (resolvent x t s j).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

theorem resolvent_eval (x : α → K) (t s j : ℕ) (y : K) :
    (resolvent x t s j).IsRoot y ↔ ∃ A, A.card = j ∧ y = label x t s A := by
  simp [IsRoot, resolvent, eval_prod,Finset.prod_eq_zero_iff,sub_eq_zero]

theorem action_order (x : α → AlgebraicClosure K)
    (τ : Absolute K) (g : Perm α) (hg : ∀ i, τ (x i) = x (g i)) (t : ℕ)
    (σ : Perm α) : τ (ordering x t σ) = ordering x t (g * σ) := by
  simp only [ordering,orderPoly,eval_finsetSum,eval_monomial,map_sum,map_mul,map_pow,
    map_natCast,hg,Perm.mul_apply]

theorem action_label (x : α → AlgebraicClosure K)
    (τ : Absolute K) (g : Perm α) (hg : ∀ i, τ (x i) = x (g i)) (t s : ℕ)
    (A : Finset (Perm α)) :
    τ (label x t s A) = label x t s (A.image (fun σ => g * σ)) := by
  simp only [label,subsetPoly,eval_prod,eval_sub,eval_X,eval_C,map_prod,map_sub,map_natCast,
    action_order x τ g hg]
  rw [Finset.prod_image (mul_right_injective g).injOn]

theorem label_fixed (x : α → AlgebraicClosure K)
    (τ : Absolute K) (g : Perm α) (hg : ∀ i, τ (x i) = x (g i)) (t s : ℕ)
    (A : Finset (Perm α)) (hi : Function.Injective (label x t s)) :
    τ (label x t s A) = label x t s A ↔ ∀ σ ∈ A, g * σ ∈ A := by
  rw [action_label _ τ g hg, hi.eq_iff]
  constructor
  · intro h σ hσ
    exact (Finset.mem_image_of_mem (fun x => g * x) hσ : g * σ ∈ A.image _ ) |>
      fun hm => h ▸ hm
  · intro h
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.image_subset_iff.mpr h
    · rw [Finset.card_image_of_injective _ (mul_right_injective g)]

theorem root_iff_stable [CharZero K] (x : α → AlgebraicClosure K)
    (action : Absolute K → Perm α) (ha : ∀ τ i, τ (x i) = x (action τ i))
    (P : K[X]) (t s j : ℕ) (hi : Function.Injective (label x t s))
    (he : P.map (algebraMap K (AlgebraicClosure K)) = resolvent x t s j) :
    (∃ y, P.IsRoot y) ↔ ∃ A, A.ncard = j ∧ Stable (Set.range action) A := by
  let ι := algebraMap K (AlgebraicClosure K)
  have h (y : K) : P.IsRoot y ↔ ∃ A, A.card = j ∧ ι y = label x t s A := by
    rw [← resolvent_eval, ← he]
    change eval y P = 0 ↔ eval (ι y) (P.map ι) = 0
    rw [eval_map, eval₂_at_apply, map_eq_zero_iff ι ι.injective]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨A,hA,hAy⟩ := (h y).mp hy
    refine ⟨↑A, by simpa using hA, ?_⟩
    rintro _ ⟨τ,rfl⟩ σ hσ
    exact (label_fixed x τ _ (ha τ) t s A hi).mp
      (by rw [← hAy]; exact τ.commutes y) _ hσ
  · rintro ⟨A,hA,hstab⟩
    let B : Finset (Perm α) := A.toFinset
    have hfix (τ : Absolute K) : τ (label x t s B) = label x t s B := by
      apply (label_fixed x τ _ (ha τ) t s B hi).mpr
      intro σ hσ
      simpa [B] using hstab _ ⟨τ,rfl⟩ σ (by simpa [B] using hσ)
    obtain ⟨y,hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr hfix
    exact ⟨y, (h y).mpr ⟨B, by rw [← Set.ncard_coe_finset]; simpa only [B, Set.coe_toFinset] using hA, hy⟩⟩

end RPH.Labels
