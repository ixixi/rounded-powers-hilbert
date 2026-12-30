module

public import RPH.SimplePrimeParameters
public import RPH.HeightBigGlueCoordinates
public import RPH.LogBoundary

@[expose] public section


/-! On a smooth model resolving the enlarged boundary, the reduced common
infinity locus of any subfamily of projective coordinates is also SNC. -/
noncomputable section
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta TopologicalSpace
open RPH.ModelHeight RPH.LogForm RPH.ProjectiveLine
open scoped Classical
namespace RPH.SimplePrime
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] MvPolynomial.gradedAlgebra ProjectiveLine.chart_open
local notation "j₀" => ProjectiveLine.chart

theorem locus_of_chart {R : Type} [CommRing R] (q : sp R ⟶ line)
    (h : (∀ x, q x ∈ openZero) ∨ (∀ x, q x ∈ openOne)) :
    ∃ g : R, ∀ x : PrimeSpectrum R, q x ∈ Set.range j₀ ↔ g ∉ x.asIdeal := by
  have he (x) : q x ∈ Set.range j₀ ↔ q x ∈ openZero := by
    rw [openZero,← chart_range]
    rfl

  rcases h with h|h
  · exact ⟨1,fun x => (he x).trans <| iff_of_true (h x) (fun hm => x.isPrime.ne_top
      ((Ideal.eq_top_iff_one _).mpr hm))⟩
  let j := Proj.awayι (grade 1) other other_mem (by decide)
  have hi : Set.range q ⊆ Set.range j := by
    rintro _ ⟨x,rfl⟩
    change q x ∈ j.opensRange
    rw [show j.opensRange = openOne from Proj.opensRange_awayι ..]
    exact h x
  obtain ⟨p,hp⟩ := Spec.map_surjective (IsOpenImmersion.lift j q hi)
  have hf := (congrArg (· ≫ j) hp).trans (IsOpenImmersion.lift_fac j q hi)
  refine ⟨p (HomogeneousLocalization.Away.isLocalizationElem other_mem (pivot_mem 1)),?_⟩
  intro x
  refine (he x).trans ?_
  rw [← hf]
  change Spec.map p x ∈ j ⁻¹ᵁ openZero ↔ _
  rw [show j ⁻¹ᵁ openZero = _ from
    Proj.awayι_preimage_basicOpen (grade 1) other_mem (by decide) (pivot_mem 1) (by decide)]
  rfl

variable {X : Scheme.{0}} {I : Type} [Finite I] (q : I → (X ⟶ line))

theorem local_equation (x : X) :
    ∃ U : X.affineOpens, x ∈ U.1 ∧ ∃ g : Γ(X,U.1),
    U.2.fromSpec ⁻¹' (commonOpen q (fun _ => j₀))ᶜ = PrimeSpectrum.zeroLocus {g} := by
  let _ := Fintype.ofFinite I
  let Y (i : I) := if q i x ∈ openZero then openZero else openOne
  have hx : x ∈ (⨅ i, q i ⁻¹ᵁ Y i) := by
    rw [← SetLike.mem_coe, Opens.coe_iInf, Set.mem_iInter]
    intro i
    change q i x ∈ Y i
    unfold Y
    split
    · assumption
    · exact (cover_coordinates _).resolve_left (by assumption)
  obtain ⟨V,hV,hv,hs⟩ := exists_isAffineOpen_mem_and_subset (X := X) hx
  let U : X.affineOpens := ⟨V,hV⟩
  have hb (i) (y) : (U.2.fromSpec ≫ q i) y ∈ Y i := by
    have h : U.2.fromSpec y ∈ U.1 := by
      rw [← SetLike.mem_coe,← U.2.range_fromSpec]
      exact Set.mem_range_self y
    exact (iInf_le (fun j => q j ⁻¹ᵁ Y j) i) (hs h)
  have hh (i) : (∀ y, (U.2.fromSpec ≫ q i) y ∈ openZero) ∨
      (∀ y, (U.2.fromSpec ≫ q i) y ∈ openOne) := by
    by_cases he : q i x ∈ openZero
    · left; simpa only [Y,ite_eq_left he] using hb i
    · right; simpa only [Y,ite_eq_right he] using hb i
  choose g hg using fun i => locus_of_chart _ (hh i)
  refine ⟨U,hv,∏ i, g i,?_⟩
  rw [← compl_compl (PrimeSpectrum.zeroLocus _),← PrimeSpectrum.basicOpen_eq_zeroLocus_compl,
    Set.preimage_compl]
  congr 1
  ext y
  change (∀ i, (U.2.fromSpec ≫ q i) y ∈ Set.range j₀) ↔ _
  refine (forall_congr' (fun i => hg i y)).trans ?_
  change (∀ i, g i ∉ y.asIdeal) ↔ ∏ i, g i ∉ y.asIdeal
  let y₀ : PrimeSpectrum Γ(X,U.1) := y
  exact (show (∀ i, g i ∉ y₀.asIdeal) ↔ ∏ i, g i ∉ y₀.asIdeal by simp [y₀.isPrime.prod_mem_iff])

def infinitySet : Closeds X := ⟨(commonOpen q (fun _ => j₀))ᶜ,
  (open_common _ _).isClosed_compl⟩

def subboundary : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal (infinitySet q)

theorem subboundary_support :
    ((subboundary q).support : Set X) = (commonOpen q (fun _ => j₀))ᶜ :=
  Scheme.IdealSheafData.coe_support_vanishingIdeal _

theorem subboundary_reduced : (subboundary q).radical = subboundary q := by
  rw [← Scheme.IdealSheafData.vanishingIdeal_support]
  exact congrArg Scheme.IdealSheafData.vanishingIdeal (SetLike.coe_injective (subboundary_support q))

theorem subboundary_principal (x : X) :
    ∃ g : O x, idealAt (subboundary q) x = (Ideal.span {g}).radical := by
  obtain ⟨U,hx,g,hg⟩ := local_equation q x
  let _ := X.presheaf.algebra_section_stalk (⟨x,hx⟩ : U.1)
  have := U.2.isLocalization_stalk ⟨x,hx⟩
  let p := (U.2.primeIdealOf ⟨x,hx⟩).asIdeal
  have he : (subboundary q).ideal U = (Ideal.span {g}).radical := by
    rw [subboundary,Scheme.IdealSheafData.vanishingIdeal_ideal]
    change PrimeSpectrum.vanishingIdeal (U.2.fromSpec ⁻¹' (commonOpen q (fun _ => j₀))ᶜ) = _
    refine (congrArg PrimeSpectrum.vanishingIdeal hg).trans ?_
    rw [← PrimeSpectrum.zeroLocus_span,PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical]
  refine ⟨algebraMap Γ(X,U.1) (O x) g,?_⟩
  rw [ideal_on_affine _ U hx,he]
  change Ideal.map (algebraMap Γ(X,U.1) (O x)) _ = _
  rw [IsLocalization.map_radical p.primeCompl,Ideal.map_span,Set.image_singleton]

theorem subboundary_snc [AlgebraicGeometry.IsIntegral X] [IsLocallyNoetherian X]
    (hreg : RegularFactorial) (D : X.IdealSheafData) (hD : HasSimpleNormalCrossings D)
    (hs : (commonOpen q (fun _ => j₀))ᶜ ⊆ (D.support : Set X)) :
    HasSimpleNormalCrossings (subboundary q) := by
  have hd : D ≤ subboundary q := Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp hs
  intro x
  obtain ⟨g,hg⟩ := subboundary_principal q x
  rw [hg]
  refine crossing_sub hreg (hD x) _ ?_
  rw [← hg]
  obtain ⟨V,hV,hx,_⟩ := exists_isAffineOpen_mem_and_subset (X := X) (x := x) (U := ⊤) trivial
  rw [ideal_on_affine D ⟨V,hV⟩ hx,ideal_on_affine _ ⟨V,hV⟩ hx]
  exact Ideal.map_mono (hd _)

end RPH.SimplePrime
