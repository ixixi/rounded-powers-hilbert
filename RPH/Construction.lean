module

public import RPH.Subsets
public import RPH.Normalize

@[expose] public section


/-! Combining bounded labels with the specialization and coefficient problems. -/
noncomputable section
open Polynomial Equiv
open scoped Classical
namespace RPH
variable {k B D : ℕ} {K L α : Type} [Field K] [Field L] [Fintype α]
namespace Labels

def scaled (P : K[X]) (a : K) (x : RootSpace P) : AlgebraicClosure K :=
  algebraMap K _ a * x.val

theorem scaled_inj (P : K[X]) {a : K} (ha : a ≠ 0) : Function.Injective (scaled P a) := by
  have hn := (map_ne_zero (algebraMap K (AlgebraicClosure K))).mpr
    ha
  exact fun _ _ h => Subtype.ext (mul_left_cancel₀ hn h)

theorem scaled_action (P : K[X]) (a : K) (τ : Absolute K) (x : RootSpace P) :
    τ (scaled P a x) = scaled P a (rootAction P τ x) := by
  rw [scaled,map_mul,τ.commutes]
  rfl

theorem scaled_special {P : K[X]} {Q : L[X]} (e : RootSpace P ≃ RootSpace Q)
    (a : L) (τ : Absolute L) (x : RootSpace P) :
    τ ((scaled Q a ∘ e) x) =
    (scaled Q a ∘ e) ((e.trans (rootAction Q τ)).trans e.symm x) := by
  simp only [Function.comp_apply, scaled_action, Equiv.trans_apply, e.apply_symm_apply]

theorem separable {x : α → K} {t s : ℕ} (hi : Function.Injective (label x t s)) (j : ℕ) :
    (resolvent x t s j).Separable :=
  separable_prod_X_sub_C_iff'.mpr fun _ _ _ _ he => hi he

theorem positive_degree (x : α → K) (t s : ℕ) {j : ℕ} {G : Set (Perm α)} (hj : j ≤ G.ncard) :
    1 ≤ (resolvent x t s j).natDegree := by
  obtain ⟨A,_,hA⟩ := Set.exists_subset_card_eq hj
  have hcard : A.toFinset.card = j := by
    rw [← Set.ncard_coe_finset,Set.coe_toFinset,hA]
  rw [resolvent, natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C,Finset.sum_const,smul_eq_mul,mul_one]
  exact Finset.card_pos.mpr ⟨A.toFinset, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard⟩⟩

def genericScale (F : Family k K) : Functions k K :=
  algebraMap (Params k K) (Functions k K) (normalized F).leadingCoeff

def specialScale (F : Family k K) (z : Fin k → ℤ) : K :=
  MvPolynomial.eval (fun i => (z i : K)) (normalized F).leadingCoeff

theorem genericScale_ne {F : Family k K} (h : F ≠ 0) : genericScale F ≠ 0 := by
  rw [genericScale, ne_eq, IsFractionRing.to_map_eq_zero_iff, leadingCoeff_eq_zero,normalized]
  exact smul_ne_zero (inv_ne_zero (pivot_ne h)) h

theorem specialScale_ne {F : Family k K} {z : Fin k → ℤ} (h : F ≠ 0)
    (hp : 1 ≤ F.natDegree) (hd : (specialize F z).natDegree = F.natDegree) :
    specialScale F z ≠ 0 := by
  have hc := inv_ne_zero (pivot_ne h)
  have hs : IsSMulRegular (Params k K) (pivot F)⁻¹ := smul_right_injective _ hc
  have hl := (natDegree_map_eq_iff.mp hd).resolve_right (Nat.ne_of_gt hp)
  rw [specialScale,normalized, leadingCoeff_smul_of_smul_regular _ hs,
    Algebra.smul_def,map_mul]
  exact mul_ne_zero (by simpa using hc) hl

theorem detects [NumberField K] {F R : Family k K} {z : Fin k → ℤ}
    (e : RootSpace (generic F) ≃ RootSpace (specialize F z)) {t s j : ℕ}
    (hi : Function.Injective (label (scaled (generic F) (genericScale F)) t s))
    (hi' : Function.Injective (label (scaled (specialize F z) (specialScale F z) ∘ e) t s))
    (hg : (generic R).map (algebraMap _ (AlgebraicClosure (Functions k K))) =
      resolvent (scaled (generic F) (genericScale F)) t s j)
    (hz : (specialize R z).map (algebraMap K (AlgebraicClosure K)) =
      resolvent (scaled (specialize F z) (specialScale F z) ∘ e) t s j) : Detects e j R := by
  constructor
  · intro y hy
    exact (root_iff_stable _ _ (scaled_action (generic F) (genericScale F)) _ _ _ _ hi hg).mp ⟨y,hy⟩
  · intro A hA hst
    exact (root_iff_stable _ _ (scaled_special e (specialScale F z)) _ _ _ _ hi' hz).mpr ⟨A,hA,hst⟩

end Labels
open Labels

/-- The finite étale specialization input, without any height assertion. -/
def OrderingComparison (k : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (F : Family k K) (z : Fin k → ℤ),
    1 ≤ F.natDegree → (generic F).Separable →
    (specialize F z).natDegree = F.natDegree → (specialize F z).Separable →
    ∃ e : RootSpace (generic F) ≃ RootSpace (specialize F z),
      specialImage e ⊆ genericImage (generic F)

/-- Descent, evaluation and size of the explicit symmetric products. -/
def SymmetricBounds (k B D : ℕ) : Prop :=
  ∃ D' : ℕ, 1 ≤ D' ∧ ∃ C : ℝ, 1 ≤ C ∧
    ∀ (z : Fin k → ℤ) (K : Type) [Field K] [NumberField K] (F : Family k K),
      Admissible B D F → (specialize F z).natDegree = F.natDegree → (specialize F z).Separable →
      ∀ (e : RootSpace (generic F) ≃ RootSpace (specialize F z)) (t s j : ℕ),
      t ≤ bound F.natDegree.factorial F.natDegree →
      s ≤ bound (2^F.natDegree.factorial) F.natDegree.factorial →
      1 ≤ j → j ≤ (genericImage (generic F)).ncard →
      ∃ R : Family k K, totalDegree R ≤ D' ∧ polyHeight R ≤ C * (polyHeight F + 1) ∧
        (generic R).map (algebraMap _ (AlgebraicClosure (Functions k K))) =
          resolvent (scaled (generic F) (genericScale F)) t s j ∧
        (specialize R z).map (algebraMap K (AlgebraicClosure K)) =
          resolvent (scaled (specialize F z) (specialScale F z) ∘ e) t s j

theorem construction (hspec : OrderingComparison k) (hb : SymmetricBounds k B D) :
    ResolventConstruction k B D := by
  obtain ⟨D',hD',C,hC,hb⟩ := hb
  refine ⟨D',hD',C,hC,?_⟩
  intro z K fld num F hf hd hz
  obtain ⟨e,he⟩ := hspec K F z hf.2.1 hf.2.2.2.2 hd hz
  have hn : F ≠ 0 := by
    intro h
    exact (Nat.ne_of_gt hf.2.1) (by rw [h,natDegree_zero])
  obtain ⟨t,s,ht,hs,hi,hi'⟩ := bounded_labels
    (scaled_inj (generic F) (genericScale_ne hn))
    ((scaled_inj (specialize F z) (specialScale_ne hn hf.2.1 hd)).comp e.injective)
  have hcard : Fintype.card (RootSpace (generic F)) = F.natDegree :=
    (card_rootSet_eq_natDegree hf.2.2.2.2 (IsAlgClosed.splits _)).trans (generic_degree F)
  rw [hcard] at ht hs
  refine ⟨e,he,?_⟩
  intro j hj hle
  obtain ⟨R,hD,hH,hg,he'⟩ := hb z K F hf hd hz e t s j ht hs hj hle
  have hm : R.Monic := by
    apply (IsFractionRing.injective (Params k K) (Functions k K)).monic_map_iff.mpr
    change (generic R).Monic
    rw [← monic_map_iff (f := algebraMap _ (AlgebraicClosure (Functions k K))),hg]
    exact resolvent_monic ..
  have hpos := positive_degree (scaled (generic F) (genericScale F)) t s hle
  rw [← hg,natDegree_map_eq_of_injective (algebraMap (Functions k K) (AlgebraicClosure (Functions k K))).injective,generic_degree] at hpos
  have hsep := Labels.separable hi j
  rw [← hg,separable_map] at hsep
  exact ⟨R,⟨hf.1,hpos,natDegree_le_totalDegree _,hD,hsep⟩,hm,hH,detects e hi hi' hg he'⟩

theorem uniform_from_products {a : Fin k → ℝ} (hreg : RegularSpecializations a)
    (hroot : RootExclusion a) (hspec : OrderingComparison k)
    (hb : ∀ B D, 1 ≤ B → 1 ≤ D → SymmetricBounds k B D) :
    Uniform a :=
  uniform_from_resolvents hreg hroot fun B D hB hD => construction hspec (hb B D hB hD)

end RPH
