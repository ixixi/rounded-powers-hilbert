module

public import RPH.ModelGeneric
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

@[expose] public section


/-! Reduction in an affine chart of a separated target, applied to each
projective-line coordinate, including the reciprocals of the torus coordinates. -/
noncomputable section
open Filter AlgebraicGeometry CategoryTheory
open scoped Classical

namespace RPH.ModelHeight

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

abbrev affine (R : Type) [CommRing R] := Spec (.of R)
abbrev pull {R S : Type} [CommRing R] [CommRing S] (h : R →+* S) :
    affine S ⟶ affine R := Spec.map (CommRingCat.ofHom h)

def atValue {R : Type} [CommRing R] (r : R) : affine R ⟶ affine (Polynomial ℤ) :=
  pull (Polynomial.eval₂RingHom (Int.castRingHom R) r)

theorem atValue_map {R S : Type} [CommRing R] [CommRing S] (h : R →+* S) (r : R) :
    pull h ≫ atValue r = atValue (h r) := by
  rw [atValue,pull,pull,← Spec.map_comp,← CommRingCat.ofHom_comp,atValue,pull]
  congr 2
  ext <;> simp

variable {Y T : Scheme.{0}} {I : Type} {R S : Type} [CommRing R] [CommRing S]

theorem dominant {h : R →+* S} (hh : Function.Injective h) : IsDominant (pull h) := by
  constructor
  change DenseRange (PrimeSpectrum.comap h)
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
    (RingHom.injective_iff_ker_eq_bot h).mp hh]
  exact bot_le

/-- A coordinate agreeing on the generic point with the value of an integral
element has that same description on the whole local scheme. -/
theorem integral_chart [T.IsSeparated] [IsDomain R] {h : R →+* S}
    (hh : Function.Injective h) (q : affine R ⟶ T) (j : affine (Polynomial ℤ) ⟶ T)
    (r : R) (he : pull h ≫ q = atValue (h r) ≫ j) : q = atValue r ≫ j := by
  have := dominant hh
  apply ext_of_isDominant (pull h)
  rw [← Category.assoc,atValue_map,he]

def commonOpen (q : I → (Y ⟶ T)) (j : I → (affine (Polynomial ℤ) ⟶ T)) : Set Y :=
  { y | ∀ i, q i y ∈ Set.range (j i) }

theorem open_common [Finite I] (q : I → (Y ⟶ T)) (j : I → (affine (Polynomial ℤ) ⟶ T))
    [∀ i, IsOpenImmersion (j i)] : IsOpen (commonOpen q j) := by
  rw [show commonOpen q j = ⋂ i, q i ⁻¹' Set.range (j i) from by
    ext y; simp [commonOpen]]
  exact isOpen_iInter_of_finite fun i =>
    (j i).isOpenEmbedding.isOpen_range.preimage (q i).continuous

theorem reduction [T.IsSeparated] [IsDomain R] {h : R →+* S} (hh : Function.Injective h)
    (q : I → (Y ⟶ T)) (j : I → (affine (Polynomial ℤ) ⟶ T))
    (y : affine R ⟶ Y) (r : I → R)
    (he : ∀ i, pull h ≫ y ≫ q i = atValue (h (r i)) ≫ j i) :
    ∀ z, y z ∈ commonOpen q j := by
  intro z i
  have e := integral_chart hh (y ≫ q i) (j i) (r i) (he i)
  exact ⟨atValue (r i) z,congrArg (fun g : affine R ⟶ T => g z) e.symm⟩

end RPH.ModelHeight
