module

public import RPH.Construction
public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
public import Mathlib.RingTheory.Polynomial.IntegralNormalization
public import Mathlib.RingTheory.Ideal.GoingUp

@[expose] public section


/-! Comparison of root permutations under specialization, using integral
closures and a single scalar separating the orderings of the special roots. -/

noncomputable section
open Polynomial Equiv RPH.Labels
open scoped Classical
namespace RPH.Ordering

variable {R B : Type} [CommRing R] [CommRing B] {K D : Type} [Field K] [Field D]

theorem extend_eval [Algebra R B] [FaithfulSMul R B] [Algebra.IsIntegral R B]
    (f : R →+* K) (s : K →+* R) (hs : ∀ x, f (s x) = x) :
    ∃ φ : B →+* AlgebraicClosure K,
      φ.comp (algebraMap R B) = (algebraMap K _).comp f := by
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  obtain ⟨Q, hQ, hP⟩ := (Ideal.nonempty_primesOver (S := B) (RingHom.ker f)).some
  let q := Ideal.Quotient.mk Q
  let κ := (q.comp (algebraMap R B)).comp s
  let : Algebra K (B ⧸ Q) := κ.toAlgebra
  have hc : (algebraMap K (B ⧸ Q)).comp f = q.comp (algebraMap R B) := by
    ext a
    change q (algebraMap R B (s (f a))) = q (algebraMap R B a)
    rw [Ideal.Quotient.eq, ← map_sub, ← Ideal.mem_of_liesOver Q (RingHom.ker f),
      RingHom.mem_ker, map_sub, hs, sub_self]
  have : Algebra.IsIntegral K (B ⧸ Q) := by
    constructor
    intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨p, hm, he⟩ := Algebra.IsIntegral.isIntegral (R := R) b
    exact ⟨p.map f, hm.map _, (map_aeval_eq_aeval_map hc p b).symm.trans
      (by rw [aeval_def, he, map_zero])⟩
  let j : B ⧸ Q →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  refine ⟨j.toRingHom.comp q, ?_⟩
  ext a
  change j ((q.comp (algebraMap R B)) a) = algebraMap K _ (f a)
  rw [← hc, RingHom.comp_apply, j.commutes]

theorem lift_root [IsDomain B] {ι : Type} [Fintype ι] (φ : B →+* K)
    {P : B[X]} (hm : P.Monic) {w : ι → B} (hi : Function.Injective w)
    (hr : ∀ i, P.eval (w i) = 0) (hc : Fintype.card ι = P.natDegree)
    {y : K} (hy : (P.map φ).eval y = 0) : ∃ i, φ (w i) = y := by
  have hsub : Finset.univ.image w ⊆ P.roots.toFinset := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((mem_roots hm.ne_zero).mpr (hr i))
  have hcard : (Finset.univ.image w).card = P.natDegree := by
    rw [Finset.card_image_of_injective _ hi, Finset.card_univ, hc]
  have he : Finset.univ.image w = P.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [hcard]
      exact P.roots.toFinset_card_le.trans (card_roots' _))
  have hdeg : P.roots.card = P.natDegree := le_antisymm (card_roots' _) (by
    rw [← hcard, he]
    exact Multiset.toFinset_card_le _)
  have hmem := (mem_roots (hm.map φ).ne_zero).mpr hy
  rw [← hm.roots_map_of_card_eq_natDegree φ hdeg, Multiset.mem_map] at hmem
  obtain ⟨x, hx, hxy⟩ := hmem
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (he.symm ▸ Multiset.mem_toFinset.mpr hx :
    x ∈ Finset.univ.image w)
  exact ⟨i, hxy⟩


variable [Algebra R D]

abbrev Points (R D : Type) [CommRing R] [Field D] [Algebra R D] :=
  ↥(integralClosure R (AlgebraicClosure D))

def act (σ : Absolute D) : Points R D →+* Points R D :=
  (σ.toRingHom.comp (integralClosure R (AlgebraicClosure D)).val.toRingHom).codRestrict
    (integralClosure R (AlgebraicClosure D)) (fun x =>
      IsIntegral.map σ (show IsIntegral R x.val from x.property))

theorem eval_zero {P : R[X]} {x : Points R D} (hx : aeval x.val P = 0) :
    (P.map (algebraMap R (Points R D))).eval x = 0 := by
  rw [eval_map_algebraMap]
  apply (show Function.Injective (integralClosure R (AlgebraicClosure D)).val from Subtype.val_injective)
  rw [map_zero, ← aeval_algHom_apply]
  exact hx

theorem conjugates {p : D[X]} (hp : Irreducible p)
    (i j : RootSpace p) : ∃ σ : Absolute D, σ i.val = j.val := by
  let E := AlgebraicClosure D
  have : Fact (p.map (algebraMap D E)).Splits := ⟨IsAlgClosed.splits _⟩
  obtain ⟨g, hg⟩ := (Gal.galAction_isPretransitive p E hp).exists_smul_eq i j
  obtain ⟨σ, rfl⟩ := Gal.restrict_surjective p E g
  exact ⟨σ, (Gal.galActionHom_restrict p E σ i).symm.trans (congrArg Subtype.val hg)⟩

theorem lift_scalar [CharZero D] [IsDomain R] [IsFractionRing R D] [IsIntegrallyClosed R]
    {f : R →+* K} {φ : Points R D →+* AlgebraicClosure K}
    (hφ : φ.comp (algebraMap R (Points R D)) = (algebraMap K _).comp f)
    (τ : Absolute K) (b : Points R D) :
    ∃ σ : Absolute D, φ (act σ b) = τ (φ b) := by
  let P := minpoly R b
  let p := minpoly D b.val
  have hb : IsIntegral R b := Algebra.IsIntegral.isIntegral _
  have hm : P.Monic := minpoly.monic hb
  have he : p = P.map (algebraMap R D) :=
    minpoly.isIntegrallyClosed_eq_field_fractions D (AlgebraicClosure D) hb
  have hi : IsIntegral D b.val := Algebra.IsIntegral.isIntegral _
  have hir : Irreducible p := minpoly.irreducible hi
  let i : RootSpace p := ⟨b.val, mem_rootSet.mpr ⟨hir.ne_zero, minpoly.aeval _ _⟩⟩
  choose σ hσ using fun j => conjugates hir i j
  let w : RootSpace p → Points R D := fun j => act (σ j) b
  have hw (j : RootSpace p) : (w j).val = j.val := hσ j
  have hw' : Function.Injective w :=
    fun a b h => Subtype.ext (by rw [← hw a, ← hw b, h])
  have hr (j : RootSpace p) : (P.map (algebraMap R (Points R D))).eval (w j) = 0 := by
    apply eval_zero
    rw [hw, ← aeval_map_algebraMap D, ← he]
    exact aeval_eq_zero_of_mem_rootSet j.property
  have hc : Fintype.card (RootSpace p) = (P.map (algebraMap R (Points R D))).natDegree := by
    rw [card_rootSet_eq_natDegree hir.separable (IsAlgClosed.splits _), he,
      hm.natDegree_map, hm.natDegree_map]
  have hτ : (τ.toRingHom.comp φ).comp (algebraMap R (Points R D)) = φ.comp
      (algebraMap R (Points R D)) := by
    rw [RingHom.comp_assoc, hφ]
    ext a
    exact τ.commutes (f a)
  obtain ⟨j, hj⟩ := lift_root φ (hm.map _) hw' hr hc (y := τ (φ b)) (by
    rw [map_map, ← eval₂_eq_eval_map, ← hτ]
    refine (hom_eval₂ P (algebraMap R (Points R D)) (τ.toRingHom.comp φ) b).symm.trans ?_
    change (τ.toRingHom.comp φ) (aeval b (minpoly R b)) = 0
    rw [minpoly.aeval, map_zero])
  exact ⟨σ j, hj⟩


theorem scaled_eval (f : R →+* K) {F : R[X]} (hn : 1 ≤ F.natDegree)
    (i : RootSpace (F.map f)) :
    F.integralNormalization.eval₂ ((algebraMap K _).comp f)
      (scaled (F.map f) (f F.leadingCoeff) i) = 0 := by
  unfold scaled
  rw [← RingHom.comp_apply (algebraMap K (AlgebraicClosure K)) f,
    integralNormalization_eval₂_leadingCoeff_mul hn, ← eval₂_map]
  exact mul_eq_zero_of_right _ (aeval_eq_zero_of_mem_rootSet i.property)

theorem match_roots [IsDomain R] [IsFractionRing R D]
    {f : R →+* K} {φ : Points R D →+* AlgebraicClosure K}
    (hφ : φ.comp (algebraMap R (Points R D)) = (algebraMap K _).comp f)
    {F : R[X]} (hn : 1 ≤ F.natDegree) (hg : (F.map (algebraMap R D)).Separable)
    (hd : (F.map f).natDegree = F.natDegree) (hs : (F.map f).Separable) :
    ∃ (e : RootSpace (F.map (algebraMap R D)) ≃ RootSpace (F.map f))
      (w : RootSpace (F.map (algebraMap R D)) → Points R D),
      (∀ σ : Absolute D, ∀ i, act σ (w i) = w (rootAction _ σ i)) ∧
      (∀ i, φ (w i) = scaled (F.map f) (f F.leadingCoeff) (e i)) := by
  have hF : F ≠ 0 := fun h => (Nat.ne_of_gt hn) (by rw [h, natDegree_zero])
  have hl := (natDegree_map_eq_iff.mp hd).resolve_right (Nat.ne_of_gt hn)
  have hm := monic_integralNormalization hF
  let p := F.map (algebraMap R D)
  let a := algebraMap R D F.leadingCoeff
  have ha : a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R D)).mpr
    (leadingCoeff_ne_zero.mpr hF)
  have hw (i : RootSpace p) : aeval (scaled p a i) F.integralNormalization = 0 := by
    rw [aeval_def, IsScalarTower.algebraMap_eq R D (AlgebraicClosure D)]
    exact scaled_eval (algebraMap R D) hn i
  let w : RootSpace p → Points R D := fun i =>
    ⟨scaled p a i, show IsIntegral R _ from ⟨F.integralNormalization, hm, hw i⟩⟩
  have hi : Function.Injective w :=
    fun _ _ h => scaled_inj p ha (congrArg Subtype.val h)
  have hc : Fintype.card (RootSpace p) = F.natDegree :=
    (card_rootSet_eq_natDegree hg (IsAlgClosed.splits _)).trans
      (natDegree_map_eq_of_injective (IsFractionRing.injective R D) _)
  have hx (j : RootSpace (F.map f)) : ∃ i, φ (w i) = scaled _ (f F.leadingCoeff) j := by
    apply lift_root φ (hm.map (algebraMap R (Points R D))) hi (fun i => eval_zero (hw i))
    · rw [hm.natDegree_map, natDegree_integralNormalization, hc]
    · rw [map_map, hφ, ← eval₂_eq_eval_map]
      exact scaled_eval f hn j
  choose u hu using hx
  have hb : Function.Bijective u := Fintype.bijective_iff_injective_and_card u |>.mpr
    ⟨fun i j h => scaled_inj _ hl (by rw [← hu i, ← hu j, h]),
      (card_rootSet_eq_natDegree hs (IsAlgClosed.splits _)).trans (hd.trans hc.symm)⟩
  let e := Equiv.ofBijective u hb
  refine ⟨e.symm, w, fun σ i => Subtype.ext (scaled_action p a σ i), fun i => ?_⟩
  have h : φ (w (e (e.symm i))) = _ := hu (e.symm i)
  rwa [e.apply_symm_apply] at h


theorem comparison [CharZero K] [CharZero D] [IsDomain R] [IsFractionRing R D]
    [IsIntegrallyClosed R] {f : R →+* K} {φ : Points R D →+* AlgebraicClosure K}
    (hφ : φ.comp (algebraMap R (Points R D)) = (algebraMap K _).comp f)
    {F : R[X]} (hn : 1 ≤ F.natDegree) (hg : (F.map (algebraMap R D)).Separable)
    (hd : (F.map f).natDegree = F.natDegree) (hs : (F.map f).Separable) :
    ∃ e : RootSpace (F.map (algebraMap R D)) ≃ RootSpace (F.map f),
      specialImage e ⊆ genericImage (F.map (algebraMap R D)) := by
  obtain ⟨e, w, ha, hw⟩ := match_roots hφ hn hg hd hs
  refine ⟨e, ?_⟩
  rintro _ ⟨τ, rfl⟩
  let ι := RootSpace (F.map (algebraMap R D))
  let y := scaled (F.map f) (f F.leadingCoeff) ∘ e
  have hl := (natDegree_map_eq_iff.mp hd).resolve_right (Nat.ne_of_gt hn)
  have hy : Function.Injective y := (scaled_inj _ hl).comp e.injective
  obtain ⟨t, -, hi, -⟩ := separate_both (order_inj hy) (order_inj hy)
    (order_degree _) (order_degree _)
  let b : Points R D := ∑ i : ι, w i * (t : Points R D) ^ ((Fintype.equivFin ι) i).val
  obtain ⟨σ, he⟩ := lift_scalar hφ τ b
  refine ⟨σ, hi ?_⟩
  simp only [b, map_sum, map_mul, map_pow, map_natCast, ha, hw] at he
  simp only [orderPoly, eval_finsetSum, eval_monomial]
  have hτ (i : ι) : τ (scaled (F.map f) (f F.leadingCoeff) (e i)) =
      y ((e.trans (rootAction _ τ)).trans e.symm i) := scaled_special e _ τ i
  simp only [hτ] at he
  exact he

theorem compare_at (D : Type) [Field D] [CharZero D] [CharZero K] [IsDomain R]
    [Algebra R D] [IsFractionRing R D] [IsIntegrallyClosed R]
    (f : R →+* K) (s : K →+* R) (hl : ∀ x, f (s x) = x)
    {F : R[X]} (hn : 1 ≤ F.natDegree) (hg : (F.map (algebraMap R D)).Separable)
    (hd : (F.map f).natDegree = F.natDegree) (hs : (F.map f).Separable) :
    ∃ e : RootSpace (F.map (algebraMap R D)) ≃ RootSpace (F.map f),
      specialImage e ⊆ genericImage (F.map (algebraMap R D)) := by
  have : FaithfulSMul R (Points R D) := by
    apply (faithfulSMul_iff_algebraMap_injective ..).mpr
    intro a b h
    have he : algebraMap R (AlgebraicClosure D) a = algebraMap R _ b :=
      congrArg Subtype.val h
    rw [IsScalarTower.algebraMap_eq R D (AlgebraicClosure D)] at he
    exact (IsFractionRing.injective R D) ((algebraMap D (AlgebraicClosure D)).injective he)
  obtain ⟨φ, hφ⟩ := extend_eval (B := Points R D) f s hl
  exact comparison hφ hn hg hd hs

theorem ordering_comparison (k : ℕ) : OrderingComparison k := by
  intro K _ _ F z hn hg hd hs
  let f : Params k K →+* K := MvPolynomial.eval (fun i => (z i : K))
  let : NormalizedGCDMonoid (Params k K) := Classical.arbitrary _
  exact compare_at (Functions k K) f MvPolynomial.C (fun x => MvPolynomial.eval_C x)
    hn hg hd hs

end RPH.Ordering
