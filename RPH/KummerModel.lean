module

public import RPH.KummerOrder
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section


/-! Normalize the standard charts of a product of projective lines in
the given field. The intersection is computed using valuation rings. -/
noncomputable section
open IntermediateField
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace RPH.Kummer
variable {I L : Type} [Field L] (C : Type) [Field C] [Algebra C L]

def signed (b : I → L) (i : I → Bool) (j : I) := if i j then b j else (b j)⁻¹

theorem signed_basis [Finite I] {b : I → L} (h : IsTranscendenceBasis C b) (i : I → Bool) :
    IsTranscendenceBasis C (signed b i) := by
  have e : adjoin C (Set.range b) = adjoin C (Set.range (signed b i)) := by
    apply le_antisymm
    · apply adjoin_le_iff.mpr
      rintro _ ⟨j,rfl⟩
      have h' := subset_adjoin C (Set.range (signed b i)) (Set.mem_range_self j)
      cases hi : i j
      · simpa [signed,hi] using inv_mem h'
      simpa [signed,hi] using h'
    · apply adjoin_le_iff.mpr
      rintro _ ⟨j,rfl⟩
      have h' := subset_adjoin C (Set.range b) (Set.mem_range_self j)
      unfold signed
      split
      · exact h'
      exact inv_mem h'
  have ha : Algebra.IsAlgebraic (adjoin C (Set.range (signed b i))) L :=
    e ▸ h.isAlgebraic_field
  have := isAlgebraic_adjoin_iff_top.mp ha
  exact Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite C _ h.cardinalMk_eq_trdeg.le

abbrev modelRing (b : I → L) := integralClosure (Algebra.adjoin C (Set.range b)) L

theorem model_properties [Finite I] [CharZero L] [Algebra.EssFiniteType C L]
    {b : I → L} (h : IsTranscendenceBasis C b) :
    IsNoetherianRing (modelRing C b) ∧ IsIntegrallyClosed (modelRing C b) ∧
      IsFractionRing (modelRing C b) L := by
  let A := Algebra.adjoin C (Set.range b)
  let F := adjoin C (Set.range b)
  have : Algebra.IsAlgebraic F L := h.isAlgebraic_field
  have : Algebra.EssFiniteType F L := Algebra.EssFiniteType.of_comp C F L
  have : Module.Finite F L := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have : IsIntegrallyClosed A := IsIntegrallyClosed.of_equiv h.1.aevalEquiv.toRingEquiv
  have : IsNoetherianRing A := isNoetherianRing_of_surjective (MvPolynomial I C) A
    h.1.aevalEquiv.toRingHom h.1.aevalEquiv.surjective
  exact ⟨integralClosure.isNoetherianRing (A := A) (K := F) L,
    integralClosure.isIntegrallyClosedOfFiniteExtension (R := A) (L := L) F,
    integralClosure.isFractionRing_of_finite_extension (A := A) F L⟩

theorem normalized_mem {b : I → L} (V : ValuationSubring L)
    (hc : ∀ t, algebraMap C L t ∈ V) (hb : ∀ j, b j ∈ V)
    {x : L} (hx : x ∈ modelRing C b) : x ∈ V := by
  let S : Subalgebra C L := { V.toSubring with algebraMap_mem' := hc }
  let T := Algebra.adjoin C (Set.range b)
  have h : T ≤ S := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact hb i
  let f := (algebraMap T L).codRestrict V (fun z => h z.property)
  have hi : IsIntegral T x := hx
  have hx' : IsIntegral V x := hi.map_of_comp_eq f (RingHom.id L) rfl
  obtain ⟨y,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx'
  exact y.property

theorem model_intersection [IsAlgClosed C] (b : I → L) {x : L}
    (h : ∀ i : I → Bool, x ∈ modelRing C (signed b i)) :
    ∃ c : C, algebraMap C L c = x := by
  have hi : x ∈ (integralClosure C L).toSubring := by
    by_contra hn
    obtain ⟨V,hv,hx⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hn
    let i : I → Bool := fun j => decide (b j ∈ V)
    apply hx
    refine normalized_mem C V (fun t => hv ((integralClosure C L).algebraMap_mem t))
      (fun j => ?_) (h i)
    by_cases hj : b j ∈ V
    · simp [signed,i,hj]
    simpa [signed,i,hj] using (V.mem_or_inv_mem (b j)).resolve_left hj
  have hm := mem_algebraicClosure_iff.mpr ((show IsIntegral C x from hi).isAlgebraic)
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure C L),
      mem_bot] at hm
  exact hm

end RPH.Kummer

