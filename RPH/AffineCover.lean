module

public import RPH.Descent
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

@[expose] public section


/-! Affine charts of generically finite covers. A non-base regular function
suffices to bound the image of a chart. Clearing the coefficients in its
minimal polynomial gives an equation valid at every point of the chart. -/
noncomputable section
open Polynomial Module
open scoped Classical
namespace RPH.Covers
variable {k : ℕ} {K A L : Type} [Field K] [CommRing A] [Field L]
local notation "R₀" => Params k K
local notation "T₀" => Functions k K

def value (z : Fin k → ℤ) : R₀ →+* K := MvPolynomial.eval (fun i => (z i : K))

def points (k : ℕ) (K A : Type) [Field K] [CommRing A] [Algebra (Params k K) A] :
    Set (Fin k → ℤ) :=
  {z | ∃ p : A →+* K, p.comp (algebraMap (Params k K) A) = value z}

inductive AffineThin (K : Type) [Field K] : Set (Fin k → ℤ) → Prop
  | closed (I : Ideal (Params k K)) (hi : I ≠ ⊥) :
    AffineThin K {z | ∀ a ∈ I, value (K := K) z a = 0}
  | image (A L : Type) [CommRing A] [IsDomain A] [Field L]
      [Algebra (Params k K) A] [Algebra.FiniteType (Params k K) A]
      [Algebra A L] [IsFractionRing A L] [Algebra (Functions k K) L]
      [FiniteDimensional (Functions k K) L]
      (ht : (algebraMap A L).comp (algebraMap (Params k K) A) =
        (algebraMap (Functions k K) L).comp (algebraMap (Params k K) (Functions k K)))
      (hd : 2 ≤ finrank (Functions k K) L) :
    AffineThin K (points k K A)
  | union {s t} (hs : AffineThin K s) (ht : AffineThin K t) : AffineThin K (s ∪ t)
  | subset {s t} (ht : AffineThin K t) (h : s ⊆ t) : AffineThin K s

variable [Algebra A L] [IsFractionRing A L]

theorem regular {T : Type} [Field T] [Algebra T L] (hd : 2 ≤ finrank T L) :
    ∃ x : A, algebraMap A L x ∉ (algebraMap T L).range := by
  by_contra! h
  have hs : Function.Surjective (Algebra.linearMap T L) := by
    intro z
    obtain ⟨x,y,_,rfl⟩ := IsFractionRing.div_surjective A z
    obtain ⟨u,hu⟩ := h x
    obtain ⟨v,hv⟩ := h y
    refine ⟨u/v,?_⟩
    change algebraMap T L _ = _
    rw [map_div₀,hu,hv]
  have hle := LinearMap.finrank_le_finrank_of_surjective hs
  rw [Module.finrank_self] at hle
  omega

variable [Algebra (Params k K) A] [Algebra (Functions k K) L] [FiniteDimensional (Functions k K) L]

theorem equation (ht : (algebraMap A L).comp (algebraMap R₀ A) =
    (algebraMap T₀ L).comp (algebraMap R₀ T₀)) (hd : 2 ≤ finrank T₀ L) :
    ∃ F : Family k K, Irreducible (generic F) ∧ 2 ≤ F.natDegree ∧
      ∃ x : A, F.eval₂ (algebraMap R₀ A) x = 0 := by
  obtain ⟨x,hx⟩ := regular (A:=A) hd
  let y := algebraMap A L x
  let P := minpoly T₀ y
  have hI : IsIntegral T₀ y := Algebra.IsIntegral.isIntegral _
  have hirr : Irreducible P := minpoly.irreducible hI
  have hdeg : 2 ≤ P.natDegree := by
    have h0 : 0 < P.natDegree := minpoly.natDegree_pos hI
    have h1 : P.natDegree ≠ 1 := fun e => hx (minpoly.natDegree_eq_one_iff.mp e)
    omega
  let F := IsLocalization.integerNormalization (nonZeroDivisors R₀) P
  obtain ⟨hi,hF⟩ := Descent.denominator hirr hdeg
  refine ⟨F,hi,hF,x,?_⟩
  have hP : eval₂ (algebraMap T₀ L) y P = 0 := minpoly.aeval _ _
  have he := IsLocalization.integerNormalization_eval₂_eq_zero (nonZeroDivisors R₀) _ _ hP
  apply IsFractionRing.injective A L
  rw [map_zero,Polynomial.hom_eval₂,ht]
  exact he

theorem image_thin (ht : (algebraMap A L).comp (algebraMap R₀ A) =
    (algebraMap T₀ L).comp (algebraMap R₀ T₀)) (hd : 2 ≤ finrank T₀ L) :
    PolyThin K (points k K A) := by
  obtain ⟨F,hi,hF,x,hx⟩ := equation ht hd
  apply PolyThin.subset (.cover F hi hF)
  rintro z ⟨p,hp⟩
  refine ⟨p x,?_⟩
  change eval (p x) (F.map (value z)) = 0
  rw [eval_map,← hp,← Polynomial.hom_eval₂,hx,map_zero]

theorem to_poly {S : Set (Fin k → ℤ)} (h : AffineThin K S) : PolyThin K S := by
  induction h with
  | closed I hi =>
    obtain ⟨a,ha,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
    exact .subset (.closed a hn) (fun _ h => h a ha)
  | image A L ht hd => exact image_thin ht hd
  | union _ _ h h' => exact .union h h'
  | subset _ h ih => exact .subset ih h

end RPH.Covers
