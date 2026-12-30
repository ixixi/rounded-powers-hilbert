module

public import RPH.PointAffineProduct

@[expose] public section


/-! With the embedding induced by the affine projection, the source
function field is a rational function field over the target field. -/
noncomputable section
open Matrix MvPolynomial
namespace RPH.PointAffine
variable {K : Type} [Field K] {k l : ℕ}

/-- All elements of the rational function field are obtained from the
ground field and the coordinate variables by field operations. -/
theorem generates (S : Subfield (Functions k K))
    (hc : ∀ a : K, algebraMap K (Functions k K) a ∈ S)
    (hx : ∀ i, algebraMap (Params k K) (Functions k K) (X i) ∈ S) :
    ∀ z, z ∈ S := by
  have hp (p : Params k K) : algebraMap (Params k K) (Functions k K) p ∈ S := by
    induction p using MvPolynomial.induction_on with
    | C a => exact hc a
    | add p q h₁ h₂ => rw [map_add]; exact S.add_mem h₁ h₂
    | mul_X p i h => rw [map_mul]; exact S.mul_mem h (hx i)
  intro z
  obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective (Params k K) z
  exact S.div_mem (hp p) (hp q)

/-- Clearing denominators in the coefficients gives the full iterated
rational function field. -/
theorem iterated_fraction (d l : ℕ) (K : Type) [Field K] :
    ∃ e : FractionRing (MvPolynomial (Fin d) (Params l K)) ≃+* Functions d (Functions l K),
      ∀ a : Params l K, e (algebraMap (MvPolynomial (Fin d) (Params l K)) _ (C a)) =
        algebraMap (Functions l K) _ (algebraMap (Params l K) _ a) := by
  let P := MvPolynomial (Fin d) (Params l K)
  let Q := Params d (Functions l K)
  let L := Functions d (Functions l K)
  let f : P →+* L := (algebraMap Q L).comp (MvPolynomial.map (algebraMap (Params l K) _))
  have hf : Function.Injective f := (IsFractionRing.injective Q L).comp
    (MvPolynomial.map_injective _ (IsFractionRing.injective (Params l K) (Functions l K)))
  let φ : FractionRing P →+* L := IsFractionRing.lift hf
  have lift (p : P) : φ (algebraMap P _ p) = f p := IsFractionRing.lift_algebraMap hf p
  have const (a : Params l K) : φ (algebraMap P _ (C a)) =
      algebraMap (Functions l K) L (algebraMap (Params l K) (Functions l K) a) := by
    rw [lift]
    exact congrArg (algebraMap Q L) (MvPolynomial.map_C (σ := Fin d)
      (algebraMap (Params l K) (Functions l K)) a)
  have hs : Function.Surjective φ := by
    apply generates φ.fieldRange
    · intro x
      obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective (Params l K) x
      rw [map_div₀]
      exact φ.fieldRange.div_mem ⟨_,const p⟩ ⟨_,const q⟩
    · intro i
      refine ⟨algebraMap P _ (X i),?_⟩
      rw [lift]
      exact congrArg (algebraMap Q L) (MvPolynomial.map_X
        (algebraMap (Params l K) (Functions l K)) i)
  exact ⟨RingEquiv.ofBijective φ ⟨φ.injective,hs⟩,const⟩

variable (A : Matrix (Fin l) (Fin k) K) (b : Fin l → K)
variable (hs : Function.Surjective A.mulVec)
include hs

theorem pull_injective : Function.Injective (Linear.pull A b) := by
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hs
  obtain ⟨r,hr⟩ := Linear.section_pull A b B hB
  exact Function.LeftInverse.injective (g := r) (fun y => DFunLike.congr_fun hr y)

def fieldPull : Functions l K →+* Functions k K :=
  IsFractionRing.lift (g := (algebraMap _ _).comp (Linear.pull A b))
    ((IsFractionRing.injective _ _).comp (pull_injective A b hs))

theorem fieldPull_apply (p : Params l K) :
    fieldPull A b hs (algebraMap _ _ p) =
      algebraMap _ _ (Linear.pull A b p) :=
  IsFractionRing.lift_algebraMap _ p

/-- The extension is purely transcendental of relative dimension k−l.
The isomorphism identifies the specified pullback, on every rational
function, with the inclusion of the coefficient field. -/
theorem purely_transcendental :
    ∃ e : Functions k K ≃+* Functions (k-l) (Functions l K),
      ∀ z : Functions l K, e (fieldPull A b hs z) = algebraMap (Functions l K) _ z := by
  obtain ⟨s,hs'⟩ := polynomial_product A b hs
  obtain ⟨t,ht⟩ := iterated_fraction (k-l) l K
  let e : Functions k K ≃+* Functions (k-l) (Functions l K) :=
    (IsFractionRing.ringEquivOfRingEquiv s.symm).trans t
  have h : e.toRingHom.comp (fieldPull A b hs) = algebraMap (Functions l K) _ := by
    apply IsFractionRing.ringHom_ext (A := Params l K)
    intro p
    rw [RingHom.comp_apply,fieldPull_apply,← hs',RingEquiv.toRingHom_eq_coe]
    change t (IsFractionRing.ringEquivOfRingEquiv s.symm (algebraMap _ (Functions k K) _)) = _
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap,RingEquiv.symm_apply_apply,ht]
  exact ⟨e,DFunLike.congr_fun h⟩

omit hs in
theorem irreducible_constants (d : ℕ) {P : Polynomial K} (hi : Irreducible P) :
    Irreducible (P.map (algebraMap K (Functions d K))) := by
  let F : Family d K := P.map MvPolynomial.C
  have he : F.map (MvPolynomial.eval 0) = P := by
    unfold F
    rw [Polynomial.map_map,
      show (MvPolynomial.eval (0 : Fin d → K)).comp MvPolynomial.C = RingHom.id _ from
        RingHom.ext (fun x => by simp), Polynomial.map_id]
  have hg : generic F = P.map (algebraMap K (Functions d K)) := by
    unfold generic F
    rw [Polynomial.map_map]
    rfl
  rw [← hg]
  apply Linear.generic_of_specialization (MvPolynomial.eval 0)
  · rw [he]
    exact (Polynomial.natDegree_map_eq_of_injective (MvPolynomial.C_injective (Fin d) K) P).symm
  · rwa [he]

/-- Preservation of irreducibility under this extension follows by
specializing the new, freely adjoined variables to zero. -/
theorem irreducible_fieldPull {P : Polynomial (Functions l K)} (hi : Irreducible P) :
    Irreducible (P.map (fieldPull A b hs)) := by
  obtain ⟨e,he⟩ := purely_transcendental A b hs
  rw [← MulEquiv.irreducible_iff (Polynomial.mapEquiv e)]
  change Irreducible ((P.map (fieldPull A b hs)).map e.toRingHom)
  rw [Polynomial.map_map, show e.toRingHom.comp (fieldPull A b hs) = algebraMap _ _ from
    RingHom.ext he]
  exact irreducible_constants (k-l) hi

theorem irreducible_generic (F : Family l K) (hi : Irreducible (generic F)) :
    Irreducible (generic (F.map (Linear.pull A b))) := by
  have h := irreducible_fieldPull A b hs hi
  have he : (fieldPull A b hs).comp (algebraMap (Params l K) _) =
      (algebraMap _ _).comp (Linear.pull A b) := RingHom.ext (fieldPull_apply A b hs)
  rw [generic,Polynomial.map_map,he,← Polynomial.map_map] at h
  exact h

end RPH.PointAffine
