module

public import RPH.BoundaryPointsDegree
public import RPH.BoundaryFull

@[expose] public section


/-! The same translated and squared map on the generic point, ordinary
torus coordinates and characters of the lattice. -/

noncomputable section
open scoped Classical
open IntermediateField Multiplicative RPH.Covers
namespace RPH.BoundaryPoints
open Boundary BoundaryFull Image

variable {s r : ℕ} {K : Type} [Field K]

def pointCharacter (t : Fin s → Kˣ) : Multiplicative (Fin s → ℤ) →* Kˣ where
  toFun u := ∏ j, t j ^ u.toAdd j
  map_one' := by simp
  map_mul' u v := by simp [zpow_add, Finset.prod_mul_distrib]

theorem pointCharacter_section (t : Fin s → Kˣ) :
    torusPoint (RingHom.id K) (pointCharacter t) = t := by
  funext i
  change (∏ j, t j ^ ((Pi.single i 1 : Fin s → ℤ) j)) = t i
  simp [Pi.single_apply]

variable [NumberField K] {X : ℝ} (f : Frame (consecutive X r) K) (b : Fin r → K)

/-- The translated Laurent tuple regular on the entire torus. -/
def tuple (i : Fin r) : functionsAtTorus f.s K :=
  algebraMap (Params f.s K) _ (MvPolynomial.C (b i)) +
    coordinates f (idMap K r) 0 2 (RingHom.id K) i

theorem tuple_generic : (fun i => (tuple f b i).val) = overK f b := rfl

/-- All points over the fixed splitting field, with no integrality condition. -/
def torusImage : Set (Fin r → K) :=
  Set.range fun t : Fin f.s → Kˣ => fun i => torusEval t (tuple f b i)

theorem tuple_value (t : Fin f.s → Kˣ) (i : Fin r) :
    torusEval t (tuple f b i) = b i + ∑ u ∈ f.support,
      f.projected (idMap K r) 0 u i * ∏ j, ((t j : K) ^ 2) ^ u j := by
  rw [tuple,RingHom.map_add,torusEval_map,MvPolynomial.eval_C,coordinates,laurent_special]
  rfl

theorem tuple_character (χ : Multiplicative (Fin f.s → ℤ) →* Kˣ) :
    (fun i => torusEval (torusPoint (RingHom.id K) χ) (tuple f b i)) =
      b + ∑ u ∈ f.support, ((χ (ofAdd u) : K) ^ 2) • f.projected (idMap K r) 0 u := by
  funext i
  rw [tuple,RingHom.map_add,torusEval_map,MvPolynomial.eval_C,coordinates_special]
  rfl

theorem torusImage_iff (v : Fin r → K) :
    v ∈ torusImage f b ↔ ∃ χ : Multiplicative (Fin f.s → ℤ) →* Kˣ,
      v = b + ∑ u ∈ f.support, ((χ (ofAdd u) : K) ^ 2) • f.projected (idMap K r) 0 u := by
  constructor
  · rintro ⟨t,rfl⟩
    refine ⟨pointCharacter t,?_⟩
    rw [← tuple_character,pointCharacter_section]
  · rintro ⟨χ,rfl⟩
    exact ⟨_,tuple_character f b χ⟩

theorem lattice_iff (w : Fin r → ℤ) :
    coords K w ∈ torusImage f b ↔ w ∈ f.imageSet (idMap K r) 0 2 b :=
  torusImage_iff f b _

/-- The field and the degree here are those of the translated tuple itself. -/
theorem thin_image (hy : AlgebraicIndependent K (overK f b))
    (hd : 2 ≤ Module.finrank (adjoin K (Set.range (overK f b))) (Functions f.s K)) :
    GeometricThin K (torusImage f b) := by
  rw [← tuple_generic] at hy hd
  exact torus_degree (tuple f b) hy hd

end RPH.BoundaryPoints
