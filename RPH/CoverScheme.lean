module

public import RPH.CoverEquation
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

@[expose] public section


/-! Thinness for arbitrary integral varieties over the coordinate space.
The degree condition uses the field homomorphism induced by the actual
map on the generic point. Its injectivity expresses dominance. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Module
open scoped Classical
namespace RPH.Covers
variable {k : ℕ} {K : Type} [Field K]
local notation "R₀" => Params k K
local notation "T₀" => Functions k K
local notation "B₀" => CommRingCat.of (Params k K)
local notation "Z₀" => Spec (CommRingCat.of K)
variable {X : Scheme.{0}} (f : X ⟶ Spec (.of (Params k K)))

theorem top_inhabited [AlgebraicGeometry.IsIntegral X] : Nonempty (⊤ : X.Opens) :=
  ⟨⟨genericPoint X,trivial⟩⟩

attribute [local instance] top_inhabited

def global : R₀ →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso B₀).inv ≫ f.appTop).hom

def sections (U : X.Opens) : R₀ →+* Γ(X, U) :=
  (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.comp (global f)

def fibre (z : Fin k → ℤ) : Prop :=
  ∃ y : Z₀ ⟶ X, y ≫ f = Spec.map (CommRingCat.ofHom (value z))

def relative [AlgebraicGeometry.IsIntegral X] [Algebra (Functions k K) X.functionField] : Prop :=
  (X.germToFunctionField ⊤).hom.comp (global f) =
    (algebraMap T₀ X.functionField).comp (algebraMap R₀ T₀)

inductive Thin (K : Type) [Field K] : Set (Fin k → ℤ) → Prop
  | closed (I : Ideal (Params k K)) (hi : I ≠ ⊥) :
    Thin K {z | ∀ a ∈ I, value (K := K) z a = 0}
  | image {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [CompactSpace X]
      (f : X ⟶ Spec (.of (Params k K))) [LocallyOfFiniteType f] [IsSeparated f]
      [Algebra (Functions k K) X.functionField]
      [FiniteDimensional (Functions k K) X.functionField]
      (ht : relative f) (hd : 2 ≤ finrank (Functions k K) X.functionField) :
    Thin K {z | fibre f z}
  | union {s t} (hs : Thin K s) (ht : Thin K t) : Thin K (s ∪ t)
  | subset {s t} (ht : Thin K t) (h : s ⊆ t) : Thin K s

theorem sections_compat [AlgebraicGeometry.IsIntegral X] (U : X.Opens) [Nonempty U] :
    (X.germToFunctionField U).hom.comp (sections f U) =
      (X.germToFunctionField ⊤).hom.comp (global f) := by
  rw [sections,← RingHom.comp_assoc,← CommRingCat.hom_comp]
  unfold Scheme.germToFunctionField
  rw [TopCat.Presheaf.germ_res]

theorem point_restrict (U : X.Opens) {z : Fin k → ℤ}
    (y : Z₀ ⟶ X) (hy : y ≫ f = Spec.map (CommRingCat.ofHom (value z))) (hU : ⊤ ≤ y ⁻¹ᵁ U) :
    let _ := (sections f U).toAlgebra
    z ∈ points k K Γ(X, U) := by
  intro
  refine ⟨(y.appLE U ⊤ hU ≫ (Scheme.ΓSpecIso (.of K)).hom).hom,?_⟩
  rw [RingHom.algebraMap_toAlgebra,sections,global,← CommRingCat.hom_comp,← CommRingCat.hom_comp]
  have he : y.appLE ⊤ ⊤ (by simp) = y.appTop := by
    exact Scheme.Hom.appLE_eq_app y
  rw [Category.assoc,Category.assoc,Scheme.Hom.map_appLE_assoc,he,
    ← Scheme.Hom.comp_appTop_assoc,hy,Scheme.ΓSpecIso_naturality]
  simp

theorem union_finite {I : Type} (S : I → Set (Fin k → ℤ)) (h : ∀ i, PolyThin K (S i))
    (t : Finset I) : PolyThin K (⋃ i ∈ t, S i) := by
  induction t using Finset.induction_on with
  | empty =>
    simp
    exact .subset (.closed 1 one_ne_zero) (Set.empty_subset _)
  | @insert i t hi ih =>
    rw [Finset.set_biUnion_insert]
    exact .union (h i) ih

theorem scheme_image [AlgebraicGeometry.IsIntegral X] [CompactSpace X]
    [Algebra (Functions k K) X.functionField] [FiniteDimensional (Functions k K) X.functionField]
    (ht : relative f) (hd : 2 ≤ finrank T₀ X.functionField) :
    PolyThin K {z | fibre f z} := by
  choose U ha hm _ using fun x : X => exists_isAffineOpen_mem_and_subset
    (TopologicalSpace.Opens.mem_top x)
  have hc : Set.univ ⊆ ⋃ x : X, (U x : Set X) := fun x _ => Set.mem_iUnion.mpr ⟨x,hm x⟩
  obtain ⟨t,ht'⟩ := isCompact_univ.elim_finite_subcover _ (fun x => (U x).isOpen) hc
  let S (x : X) := let _ := (sections f (U x)).toAlgebra
                   points k K Γ(X, U x)
  have hs (x) : PolyThin K (S x) := by
    let _ := (sections f (U x)).toAlgebra
    have : Nonempty (U x) := ⟨⟨x,hm x⟩⟩
    have := functionField_isFractionRing_of_isAffineOpen X (U x) (ha x)
    exact image_thin (A := Γ(X, U x)) ((sections_compat f (U x)).trans ht) hd
  apply PolyThin.subset (union_finite S hs t)
  rintro z ⟨y,hy⟩
  let o : Z₀ := (⊥ : PrimeSpectrum K)
  obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (ht' (Set.mem_univ (y o)))
  obtain ⟨hxt,hxo⟩ := Set.mem_iUnion.mp hx
  refine Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨hxt,point_restrict f (U x) y hy ?_⟩⟩
  intro v _
  have e : v = o := Subsingleton.elim _ _
  rw [e]
  exact hxo

theorem Thin.to_poly {S : Set (Fin k → ℤ)} (h : Thin K S) : PolyThin K S := by
  induction h with
  | closed I hi => exact Covers.to_poly (.closed I hi)
  | image f ht hd => exact scheme_image f ht hd
  | union _ _ ih jh => exact .union ih jh
  | subset _ h ih => exact .subset ih h

end RPH.Covers
