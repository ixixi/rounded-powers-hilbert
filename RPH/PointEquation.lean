module

public import RPH.CoverLattice

@[expose] public section


/-! Polynomial tests on arbitrary rational points over a field.
The full image comparison keeps points above the content locus. -/
noncomputable section
open scoped Classical
namespace RPH.Pointwise
open Polynomial Module
variable {k : ℕ} {K A L : Type} [Field K] [CommRing A] [Field L]
local notation "R₀" => Params k K
local notation "T₀" => Functions k K

def pointValue (z : Fin k → K) : R₀ →+* K := MvPolynomial.eval z

inductive Test (K : Type) [Field K] : Set (Fin k → K) → Prop
  | closed (A : Params k K) (ha : A ≠ 0) :
    Test K {z | MvPolynomial.eval z A = 0}
  | cover (F : Family k K) (hi : Irreducible (generic F)) (hd : 2 ≤ F.natDegree) :
    Test K {z | ∃ y : K, (F.map (pointValue z)).IsRoot y}
  | union {s t} (hs : Test K s) (ht : Test K t) : Test K (s ∪ t)
  | subset {s t} (ht : Test K t) (h : s ⊆ t) : Test K s

def points (k : ℕ) (K A : Type) [Field K] [CommRing A] [Algebra (Params k K) A] :
    Set (Fin k → K) :=
  {z | ∃ p : A →+* K, p.comp (algebraMap (Params k K) A) = pointValue z}

inductive Affine (K : Type) [Field K] : Set (Fin k → K) → Prop
  | closed (I : Ideal (Params k K)) (hi : I ≠ ⊥) :
    Affine K {z | ∀ a ∈ I, pointValue (K := K) z a = 0}
  | image (A L : Type) [CommRing A] [IsDomain A] [Field L]
      [Algebra (Params k K) A] [Algebra.FiniteType (Params k K) A]
      [Algebra A L] [IsFractionRing A L] [Algebra (Functions k K) L]
      [FiniteDimensional (Functions k K) L]
      (ht : (algebraMap A L).comp (algebraMap (Params k K) A) =
        (algebraMap (Functions k K) L).comp (algebraMap (Params k K) (Functions k K)))
      (hd : 2 ≤ finrank (Functions k K) L) :
    Affine K (points k K A)
  | union {s t} (hs : Affine K s) (ht : Affine K t) : Affine K (s ∪ t)
  | subset {s t} (ht : Affine K t) (h : s ⊆ t) : Affine K s

variable [Algebra A L] [IsFractionRing A L]
variable [Algebra (Params k K) A] [Algebra (Functions k K) L] [FiniteDimensional (Functions k K) L]

theorem image_thin (ht : (algebraMap A L).comp (algebraMap R₀ A) =
    (algebraMap T₀ L).comp (algebraMap R₀ T₀)) (hd : 2 ≤ finrank T₀ L) :
    Test K (points k K A) := by
  obtain ⟨F,hi,hF,x,hx⟩ := Covers.equation ht hd
  apply Test.subset (.cover F hi hF)
  rintro z ⟨p,hp⟩
  refine ⟨p x,?_⟩
  change eval (p x) (F.map (pointValue z)) = 0
  rw [eval_map,← hp,← Polynomial.hom_eval₂,hx,map_zero]

theorem to_poly {S : Set (Fin k → K)} (h : Affine K S) : Test K S := by
  induction h with
  | closed I hi =>
    obtain ⟨a,ha,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
    exact .subset (.closed a hn) (fun _ h => h a ha)
  | image A L ht hd => exact image_thin ht hd
  | union _ _ h h' => exact .union h h'
  | subset _ h ih => exact .subset ih h

theorem closed (a : Params k K) (ha : a ≠ 0) :
    Affine K {z | pointValue (K := K) z a = 0} := by
  refine .subset (.closed (Ideal.span {a}) (by simpa using ha)) ?_
  intro z hz x hx
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hx
  rw [map_mul,show pointValue z a = 0 from hz,zero_mul]

variable (F : Family k K)

theorem primitive (hp : F.IsPrimitive) (hi : Irreducible (generic F)) (hd : 2 ≤ F.natDegree) :
    Affine K {z | ∃ y : K, (F.map (pointValue z)).IsRoot y} := by
  let _ : Fact (Irreducible (generic F)) := ⟨hi⟩
  let _ := (Covers.lift F).toAlgebra
  have : IsDomain (AdjoinRoot F) := Function.Injective.isDomain _ (Covers.lift_injective F hp)
  have := Covers.fraction F hp hi
  have : FiniteDimensional T₀ (AdjoinRoot (generic F)) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hi.ne_zero).basis
  refine .subset (.image (AdjoinRoot F) (AdjoinRoot (generic F)) ?_ ?_) ?_
  · exact AdjoinRoot.lift_comp_of (f := F) (by rw [← eval₂_map]; exact AdjoinRoot.eval₂_root _)
  · rw [(AdjoinRoot.powerBasis hi.ne_zero).finrank,AdjoinRoot.powerBasis_dim,generic_degree]
    exact hd
  · rintro z ⟨y,hy⟩
    have he : eval₂ (pointValue z) y F = 0 := by rw [← eval_map]; exact hy
    exact ⟨AdjoinRoot.lift (pointValue z) y he,AdjoinRoot.lift_comp_of he⟩

theorem root_locus (hi : Irreducible (generic F)) (hd : 2 ≤ F.natDegree) :
    Affine K {z | ∃ y : K, (F.map (pointValue z)).IsRoot y} := by
  let _ : NormalizedGCDMonoid R₀ := Classical.choice inferInstance
  have hn : F.content ≠ 0 := by
    rw [Ne,content_eq_zero_iff]
    intro he
    simp [he] at hd
  have hne : algebraMap R₀ T₀ F.content ≠ 0 := (map_ne_zero_iff _
    (IsFractionRing.injective R₀ T₀)).mpr hn
  have hp : Irreducible (generic F.primPart) := by
    have e := congrArg (generic (K:=K)) F.eq_C_content_mul_primPart
    rw [show generic F = C (algebraMap R₀ T₀ F.content) * generic F.primPart by
      simpa only [generic,Polynomial.map_mul,map_C] using e] at hi
    exact ((irreducible_mul_iff.mp hi).resolve_left
      (fun h => h.1.not_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hne)))).1
  refine .subset (.union (closed _ hn) (primitive _ F.isPrimitive_primPart hp
    (by rwa [natDegree_primPart]))) ?_
  rintro z ⟨y,hy⟩
  change eval y (F.map (pointValue z)) = 0 at hy
  rw [F.eq_C_content_mul_primPart,Polynomial.map_mul,map_C,eval_mul,eval_C,mul_eq_zero] at hy
  exact hy.imp id (fun h => ⟨y,h⟩)

theorem iff_poly {S : Set (Fin k → K)} : Affine K S ↔ Test K S := by
  refine ⟨to_poly,fun h => ?_⟩
  induction h with
  | closed a ha => exact closed a ha
  | cover F hi hd => exact root_locus F hi hd
  | union _ _ h h' => exact .union h h'
  | subset _ h ih => exact .subset ih h

end RPH.Pointwise
