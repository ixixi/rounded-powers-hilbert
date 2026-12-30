module

public import RPH.JointInertia
public import RPH.JointImage

@[expose] public section


/-! One specialization of the integral roots respects every monic factor and
identifies the special permutation image with a subgroup of the generic image. -/

noncomputable section
open Polynomial Equiv
open scoped Classical
namespace RPH

/-- A single positive integer separates all orderings, even for the empty
root set. Reserve zero in addition to the collision set. -/
theorem Labels.positive_order {α K : Type} [Fintype α] [Field K] [CharZero K]
    {y : α → K} (hy : Function.Injective y) :
    ∃ t : ℕ, 0 < t ∧ t ≤ (Fintype.card α).factorial ^ 2 * Fintype.card α + 1 ∧
      Function.Injective (Labels.ordering y t) := by
  let B := (Fintype.card (Perm α)) ^ 2 * Fintype.card α + 2
  have hc : (insert 0 (Labels.collisions (Labels.orderPoly y) B)).card <
      (Finset.range B).card := by
    rw [Finset.card_range]
    exact lt_of_le_of_lt ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (Labels.collision_bound _ (Labels.order_degree y) B) 1))
      (Nat.lt_succ_self _)
  obtain ⟨t, ht, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  have ht' := Finset.mem_range.mp ht
  refine ⟨t, Nat.pos_of_ne_zero (fun h => hn (Finset.mem_insert.mpr (.inl h))), ?_,
    Labels.separates (Labels.order_inj hy) ht'
      (fun h => hn (Finset.mem_insert.mpr (.inr h)))⟩
  simpa only [Fintype.card_perm] using Nat.le_of_lt_succ ht'

namespace Ordering
open Labels
variable {R D K : Type} [CommRing R] [Field D] [Field K] [Algebra R D]
  {f : R →+* K} {φ : Points R D →+* AlgebraicClosure K}

/-- Any polynomial vanishing at an integral point still vanishes at its image. -/
theorem root_at_image
    (hφ : φ.comp (algebraMap R (Points R D)) = (algebraMap K _).comp f)
    {P : R[X]} {x : Points R D} (hx : aeval x.val (P.map (algebraMap R D)) = 0) :
    aeval (φ x) (P.map f) = 0 := by
  rw [aeval_map_algebraMap] at hx
  rw [← map_aeval_eq_aeval_map hφ.symm, ← eval_map_algebraMap, eval_zero hx, map_zero]

/-- A specialized root of a factor cannot also be a root of its cofactor. -/
theorem factor_membership
    (hφ : φ.comp (algebraMap R (Points R D)) = (algebraMap K _).comp f)
    {F : R[X]} (hs : (F.map f).Separable)
    {x : Points R D} (hx : aeval x.val (F.map (algebraMap R D)) = 0)
    {Q : R[X]} (hm : Q.Monic) (hq : Q ∣ F) :
    x.val ∈ (Q.map (algebraMap R D)).rootSet (AlgebraicClosure D) ↔
      φ x ∈ (Q.map f).rootSet (AlgebraicClosure K) := by
  rw [mem_rootSet, mem_rootSet, and_iff_right (hm.map _).ne_zero,
    and_iff_right (hm.map _).ne_zero]
  refine ⟨fun h => root_at_image hφ h, fun h => ?_⟩
  obtain ⟨S, rfl⟩ := hq
  rw [Polynomial.map_mul, map_mul, mul_eq_zero] at hx
  rw [Polynomial.map_mul] at hs
  have hc := (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K (AlgebraicClosure K) _ _).mp
    hs.isCoprime (φ x)
  exact hx.resolve_right (fun h' => (hc.resolve_left (not_not.mpr h)) (root_at_image hφ h'))

/-- The positive separator is fixed before the special automorphism is chosen. -/
theorem image_of_direct [CharZero D] [CharZero K] [IsDomain R] [IsFractionRing R D]
    [IsIntegrallyClosed R]
    (hφ : φ.comp (algebraMap R (Points R D)) = (algebraMap K _).comp f)
    {P : D[X]} {Q : K[X]} (e : RootSpace P ≃ RootSpace Q)
    (b : RootSpace P → Points R D) (hb : ∀ i, (b i).val = i.val)
    (he : ∀ i, φ (b i) = (e i).val) :
    specialImage e ⊆ genericImage P := by
  let y : RootSpace P → AlgebraicClosure K := fun i => (e i).val
  have hy : Function.Injective y := Subtype.val_injective.comp e.injective
  obtain ⟨t, _, _, hi⟩ := positive_order hy
  let w : Points R D :=
    ∑ i, b i * (t : Points R D) ^ ((Fintype.equivFin (RootSpace P)) i).val
  rintro _ ⟨τ, rfl⟩
  obtain ⟨σ, hw⟩ := lift_scalar hφ τ w
  have ha (i) : act σ (b i) = b (rootAction P σ i) := by
    apply Subtype.ext
    change σ (b i).val = (b _).val
    rw [hb, hb]
    rfl
  have hτ (i) : τ (e i).val = y ((e.trans (rootAction Q τ)).trans e.symm i) := by
    simp only [y, Equiv.trans_apply, e.apply_symm_apply]
    rfl
  refine ⟨σ, hi ?_⟩
  simp only [w, map_sum, map_mul, map_pow, map_natCast, ha, he, hτ] at hw
  simp only [ordering, orderPoly, eval_finsetSum, eval_monomial]
  exact hw

/-- For any extension of the evaluation map the actual images of the roots give
one bijection simultaneously respecting every monic divisor and both actions. -/
theorem monic_comparison [CharZero D] [CharZero K] [IsDomain R] [IsFractionRing R D]
    [IsIntegrallyClosed R]
    (hφ : φ.comp (algebraMap R (Points R D)) = (algebraMap K _).comp f)
    {F : R[X]} (hm : F.Monic) (hg : (F.map (algebraMap R D)).Separable)
    (hs : (F.map f).Separable) :
    ∃ (e : RootSpace (F.map (algebraMap R D)) ≃ RootSpace (F.map f))
      (b : RootSpace (F.map (algebraMap R D)) → Points R D),
      (∀ i, (b i).val = i.val) ∧ (∀ i, φ (b i) = (e i).val) ∧
      (∀ Q : R[X], Q.Monic → Q ∣ F → ∀ i : RootSpace (F.map (algebraMap R D)),
        i.val ∈ (Q.map (algebraMap R D)).rootSet (AlgebraicClosure D) ↔
          (e i).val ∈ (Q.map f).rootSet (AlgebraicClosure K)) ∧
      specialImage e ⊆ genericImage (F.map (algebraMap R D)) := by
  obtain ⟨b, hb, hi⟩ := Joint.integral_roots f hφ hm hg hs
  have hx (i) : aeval (b i).val (F.map (algebraMap R D)) = 0 := by
    rw [hb]
    exact aeval_eq_zero_of_mem_rootSet i.property
  let u : RootSpace (F.map (algebraMap R D)) → RootSpace (F.map f) := fun i =>
    ⟨φ (b i), mem_rootSet.mpr ⟨hs.ne_zero, root_at_image hφ (hx i)⟩⟩
  have hu : Function.Bijective u := by
    apply (Fintype.bijective_iff_injective_and_card u).mpr
    refine ⟨fun i j h => hi (congrArg Subtype.val h), ?_⟩
    rw [card_rootSet_eq_natDegree hg (IsAlgClosed.splits _),
      card_rootSet_eq_natDegree hs (IsAlgClosed.splits _), hm.natDegree_map, hm.natDegree_map]
  let e := Equiv.ofBijective u hu
  have he (i) : φ (b i) = (e i).val := rfl
  refine ⟨e, b, hb, he, ?_, image_of_direct hφ e b hb he⟩
  intro Q hQ hq i
  rw [← hb i, ← he i]
  exact factor_membership hφ hs (hx i) hQ hq

/-- Simultaneous labels for all monic factors of the monic model over K[Y]. -/
theorem monic_labels {k : ℕ} [CharZero K] {F : Family k K} (z : Fin k → ℤ)
    (hm : F.Monic) (hg : (generic F).Separable) (hs : (specialize F z).Separable) :
    ∃ (φ : Points (Params k K) (Functions k K) →+* AlgebraicClosure K)
      (e : RootSpace (generic F) ≃ RootSpace (specialize F z))
      (b : RootSpace (generic F) → Points (Params k K) (Functions k K)),
      φ.comp (algebraMap (Params k K) _) =
        (algebraMap K _).comp (MvPolynomial.eval (fun i => (z i : K))) ∧
      (∀ i, (b i).val = i.val) ∧ (∀ i, φ (b i) = (e i).val) ∧
      (∀ Q : Family k K, Q.Monic → Q ∣ F → ∀ i : RootSpace (generic F),
        i.val ∈ (generic Q).rootSet (AlgebraicClosure (Functions k K)) ↔
          (e i).val ∈ (specialize Q z).rootSet (AlgebraicClosure K)) ∧
      specialImage e ⊆ genericImage (generic F) := by
  let f : Params k K →+* K := MvPolynomial.eval (fun i => (z i : K))
  let : NormalizedGCDMonoid (Params k K) := Classical.arbitrary _
  have : FaithfulSMul (Params k K) (Points (Params k K) (Functions k K)) := by
    apply (faithfulSMul_iff_algebraMap_injective ..).mpr
    intro a b h
    have he : algebraMap (Params k K) (AlgebraicClosure (Functions k K)) a =
        algebraMap (Params k K) _ b := congrArg Subtype.val h
    rw [IsScalarTower.algebraMap_eq (Params k K) (Functions k K) _] at he
    exact (IsFractionRing.injective (Params k K) (Functions k K))
      ((algebraMap (Functions k K) (AlgebraicClosure (Functions k K))).injective he)
  obtain ⟨φ, hφ⟩ := extend_eval (B := Points (Params k K) (Functions k K)) f
    MvPolynomial.C (fun x => MvPolynomial.eval_C x)
  obtain ⟨e, b, he⟩ := monic_comparison hφ hm hg hs
  exact ⟨φ, e, b, hφ, he⟩

/-- When the actions are preserved, the same direct labels give equality.
The comparison witnessing `SameAction` may use a different bijection. -/
theorem image_eq_of_same {P : D[X]} {Q : K[X]} (e : RootSpace P ≃ RootSpace Q)
    (hi : specialImage e ⊆ genericImage P) (ha : SameAction P Q) :
    specialImage e = genericImage P := by
  have he : specialImage e = e.symm.permCongr '' genericImage Q := by
    ext g
    constructor
    · rintro ⟨τ, rfl⟩
      exact ⟨_, ⟨τ, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨τ, rfl⟩, rfl⟩
      exact ⟨τ, rfl⟩
  apply Set.eq_of_subset_of_ncard_le hi
  rw [he, Set.ncard_image_of_injective _ e.symm.permCongr.injective, Joint.image_card,
    Joint.image_card, Joint.same_order ha]

end Ordering
end RPH
