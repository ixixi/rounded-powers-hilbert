module

public import RPH.CoverComparison
public import RPH.LiftCriterion

@[expose] public section


/-! Thin sets in the entire affine space and their integer points. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter
open scoped Classical ENNReal
namespace RPH.Covers
variable {k : ℕ} {K : Type} [Field K]

def coords (K : Type) [Field K] (z : Fin k → ℤ) : Fin k → K := fun i => z i

inductive GeometricThin (K : Type) [Field K] : Set (Fin k → K) → Prop
  | closed (I : Ideal (Params k K)) (hi : I ≠ ⊥) :
    GeometricThin K {z | ∀ a ∈ I, MvPolynomial.eval z a = 0}
  | image {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [CompactSpace X]
      (f : X ⟶ Spec (.of (Params k K))) [LocallyOfFiniteType f] [IsSeparated f]
      [Algebra (Functions k K) X.functionField]
      [FiniteDimensional (Functions k K) X.functionField]
      (ht : relative f) (hd : 2 ≤ finrank (Functions k K) X.functionField) :
    GeometricThin K {z | ∃ y : Spec (.of K) ⟶ X,
      y ≫ f = Spec.map (CommRingCat.ofHom (MvPolynomial.eval z))}
  | union {s t} (hs : GeometricThin K s) (ht : GeometricThin K t) : GeometricThin K (s ∪ t)
  | subset {s t} (ht : GeometricThin K t) (h : s ⊆ t) : GeometricThin K s

theorem lattice {T : Set (Fin k → K)} (h : GeometricThin K T) : PolyThin K (coords K ⁻¹' T) := by
  apply comparison.mp
  induction h with
  | closed I hi => exact .closed I hi
  | image f ht hd => exact .image f ht hd
  | union _ _ ih jh => exact .union ih jh
  | subset _ h ih => exact .subset ih (Set.preimage_mono h)

theorem extension {S : Set (Fin k → ℤ)} (h : PolyThin K S) : GeometricThin K (coords K '' S) := by
  replace h := comparison.mpr h
  induction h with
  | closed I hi => exact .subset (.closed I hi) (by rintro _ ⟨x,hx,rfl⟩; exact hx)
  | image f ht hd => exact .subset (.image f ht hd) (by rintro _ ⟨x,hx,rfl⟩; exact hx)
  | union _ _ ih jh => rw [Set.image_union]; exact .union ih jh
  | subset _ h ih => exact .subset ih (Set.image_mono h)

theorem geometric_iff {S : Set (Fin k → ℤ)} :
    PolyThin K S ↔ GeometricThin K (coords K '' S) :=
  ⟨extension,fun h => .subset (lattice h) (Set.subset_preimage_image _ _)⟩

def UH (K : Type) [Field K] (z : ℕ → Fin k → ℤ) : Prop :=
  ∀ T, GeometricThin K T → {m | coords K (z m) ∈ T}.Finite

def AllUH (z : ℕ → Fin k → ℤ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], UH L z

theorem uh_iff {z : ℕ → Fin k → ℤ} : UH K z ↔ PolyUH K z := by
  refine ⟨fun h S hS => ?_, fun h T hT => h _ (lattice hT)⟩
  exact (h _ (extension hS)).subset (fun m hm => Set.mem_image_of_mem _ hm)

theorem all_iff {z : ℕ → Fin k → ℤ} : AllUH z ↔ AllPolyUH z :=
  ⟨fun h L _ _ => uh_iff.mp (h L),fun h L _ _ => uh_iff.mpr (h L)⟩

theorem descent [NumberField K] {T : Set (Fin k → K)} (ht : GeometricThin K T) :
    GeometricThin ℚ (coords ℚ '' (coords K ⁻¹' T)) :=
  extension (Descent.thin_descent k K _ (lattice ht))

end RPH.Covers
