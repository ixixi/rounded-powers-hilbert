module

public import RPH.HeightBigDimension
public import RPH.HeightBigRatios
public import Mathlib.AlgebraicGeometry.FunctionField

@[expose] public section


/-! An Ω-valued generic point embeds each affine coordinate ring in Ω.
This bounds the dimension of the whole scheme, including points outside
the chosen chart. -/
noncomputable section
open Filter CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta TopologicalSpace
open scoped Classical
namespace RPH.ModelHeight
open Fibre
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {K Ω I R : Type} [Field K] [Field Ω] [Algebra K Ω]
    {X : Scheme.{0}} {π : X ⟶ sp K} [AlgebraicGeometry.IsIntegral X]
    {H : X.Modules}
namespace Dimension

omit [AlgebraicGeometry.IsIntegral X] in
attribute [local instance] specializationOrder in
theorem scheme_le {d : ℕ}
    (h : ∀ U : X.Opens, IsAffineOpen U → Nonempty U → ringKrullDim Γ(X,U) ≤ d) :
    topologicalKrullDim X ≤ d := by
  rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints,
    Order.krullDim_eq_iSup_coheight]
  apply iSup_le
  intro x
  obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset (X := X) (x := x) (U := ⊤) trivial
  have hd : topologicalKrullDim U.toScheme ≤ d := by
    rw [IsHomeomorph.topologicalKrullDim_eq _ hU.isoSpec.hom.homeomorph.isHomeomorph]
    exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(X,U)).le.trans
      (h U hU ⟨⟨x,hx⟩⟩)
  let z : U.toScheme := ⟨x,hx⟩
  rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints] at hd
  change (↑(Order.coheight (U.ι z)) : WithBot ℕ∞) ≤ _
  rw [U.ι.isOpenEmbedding.coheight_eq U.ι]
  exact (Order.coheight_le_krullDim z).trans hd

theorem generic_le (y : sp Ω ⟶ X) (hy : y ≫ π = spMap (algebraMap K Ω))
    (hg : supp y = genericPoint X) {d : ℕ} (hd : Algebra.trdeg K Ω ≤ d) :
    topologicalKrullDim X ≤ d := by
  apply scheme_le
  intro U _ hn
  have h : supp y ∈ U := by
    rw [hg]
    exact ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using hn)
  let i : U ⟶ ⊤ := homOfLE le_top
  let ρ := (X.presheaf.map i.op).hom.comp
    (π.appTop.hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom)
  let := ρ.toAlgebra
  let f : Γ(X,U) →ₐ[K] Ω :=
    { scalar (evalAt y) U h with
      commutes' := by
        intro a
        change evalAt y (X.presheaf.germ U _ h
          (X.presheaf.map i.op (π.appTop ((Scheme.ΓSpecIso (.of K)).inv a)))) = _
        rw [X.presheaf.germ_res_apply]
        exact evalAt_const y hy a }
  have hi (z : X) (hz : z = genericPoint X) (g : O z →+* Ω) : Function.Injective g := by
    subst z
    let : Field (O (genericPoint X)) := inferInstanceAs (Field X.functionField)
    exact g.injective
  exact ring_le f ((hi _ hg (evalAt y)).comp (germ_injective_of_isIntegral X _ h)) hd

variable [CommRing R] [IsDomain R]
theorem chart_generic (i : sp R ⟶ X) [IsOpenImmersion i] (ι : R →+* Ω)
    (hι : Function.Injective ι) : supp (spMap ι ≫ i) = genericPoint X := by
  have h : spMap ι (IsLocalRing.closedPoint Ω) = genericPoint (sp R) := by
    rw [genericPoint_eq_bot_of_affine]
    change PrimeSpectrum.comap ι (IsLocalRing.closedPoint Ω) = ⊥
    rw [Subsingleton.elim (IsLocalRing.closedPoint Ω) (⊥ : PrimeSpectrum Ω)]
    ext r
    change ι r ∈ (⊥ : Ideal Ω) ↔ r ∈ (⊥ : Ideal R)
    exact map_eq_zero_iff ι hι
  exact (congrArg i h).trans (genericPoint_eq_of_isOpenImmersion i)

end Dimension

variable [CharZero K] [IsProper π]

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem big_of_algebraic_ratios [Finite I] (setup : Setup) (hh : IsLine H)
    (y : sp Ω ⟶ X) (hy : y ≫ π = spMap (algebraMap K Ω))
    (hg : supp y = genericPoint X)
    (b : StalkCoordinates H) (s₀ : Γ(H,⊤)) (h₀ : value b s₀ y trivial ≠ 0)
    (u : I → Ω)
    (hs : ∀ i, ∃ s : Γ(H,⊤), value b s y trivial / value b s₀ y trivial = u i)
    (ha : Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range u)) Ω) :
    Big π H := by
  have : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range u)) Ω :=
    Algebra.IsAlgebraic.trans _ (IntermediateField.adjoin K (Set.range u)) _
  obtain ⟨T,hT,hb⟩ := exists_isTranscendenceBasis_subset (R := K) (Set.range u)
  let _ := ((Set.finite_range u).subset hT).fintype
  have ht : Algebra.trdeg K Ω ≤ Fintype.card T := by
    rw [← hb.cardinalMk_eq_trdeg,Cardinal.mk_fintype]
  have hsec (a : T) : ∃ s : Γ(H,⊤), value b s y trivial / value b s₀ y trivial = a := by
    obtain ⟨i,hi⟩ := hT a.property
    exact hi ▸ hs i
  choose t ht' using hsec
  apply big_of_ratios setup hh (Dimension.generic_le y hy hg ht) y hy b s₀ t h₀
  rw [show (fun a => value b (t a) y trivial / value b s₀ y trivial) =
    ((↑) : T → Ω) from funext ht']
  exact hb.1

variable [CommRing R] [IsDomain R] [Algebra K R]
    (i : sp R ⟶ X) [IsOpenImmersion i] (hi : i ≫ π = spMap (algebraMap K R))
    (ι : R →+* Ω) (hι : Function.Injective ι)
    (hc : ∀ a, ι (algebraMap K R a) = algebraMap K Ω a)

include hi hι hc in
theorem big_of_affine_generators [Finite I] (setup : Setup) (hh : IsLine H)
    (hfield : ∀ y : Ω, ∃ a b : R, ι b ≠ 0 ∧ ι a / ι b = y)
    (u : I → R) (hu : Algebra.adjoin K (Set.range u) = ⊤)
    (b : StalkCoordinates H) (s₀ : Γ(H,⊤)) (h₀ : value b s₀ (spMap ι ≫ i) trivial ≠ 0)
    (hs : ∀ j, ∃ s : Γ(H,⊤), value b s (spMap ι ≫ i) trivial /
      value b s₀ (spMap ι ≫ i) trivial = ι (u j)) :
    Big π H := by
  have hy : (spMap ι ≫ i) ≫ π = spMap (algebraMap K Ω) := by
    rw [Category.assoc,hi,spMap,spMap,← Spec.map_comp,← CommRingCat.ofHom_comp,
      show ι.comp (algebraMap K R) = algebraMap K Ω from RingHom.ext hc]
  refine big_of_algebraic_ratios setup hh _ hy (Dimension.chart_generic i ι hι)
    b s₀ h₀ (ι ∘ u) hs ?_
  let g : R →ₐ[K] Ω := { ι with commutes' := hc }
  let L := IntermediateField.adjoin K (Set.range (ι ∘ u))
  have hL (x : R) : ι x ∈ L := by
    have h : Algebra.adjoin K (Set.range u) ≤ L.toSubalgebra.comap g := by
      apply Algebra.adjoin_le
      rintro _ ⟨j,rfl⟩
      exact IntermediateField.subset_adjoin K _ (Set.mem_range_self (f := ι ∘ u) j)
    rw [hu] at h
    exact h (show x ∈ (⊤ : Subalgebra K R) from Algebra.mem_top)
  refine ⟨fun y => ?_⟩
  obtain ⟨a,b,_,e⟩ := hfield y
  rw [← e]
  exact isAlgebraic_algebraMap (⟨_,L.div_mem (hL a) (hL b)⟩ : L)

end RPH.ModelHeight
