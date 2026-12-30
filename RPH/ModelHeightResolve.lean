module

public import RPH.ModelHeightCriterion

@[expose] public section


/-! Resolving the projective graph along the common boundary. On the
source of the resolution each prescribed coordinate survives after a
single principal localization of the original affine chart. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Vojta
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {K R Ω I : Type} [Field K] [CharZero K] [CommRing R] [IsDomain R] [Field Ω]
    {X Y T : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (i : sp R ⟶ X) [IsOpenImmersion i]

abbrev restrictChart (a : R) : sp (Localization.Away a) ⟶ sp R :=
  spMap (algebraMap R (Localization.Away a))

theorem shrink (g : Y ⟶ X) (hg : Birat g) :
    ∃ (a : R) (_ : a ≠ 0) (k : sp (Localization.Away a) ⟶ Y),
      IsOpenImmersion k ∧ k ≫ g = restrictChart a ≫ i := by
  obtain ⟨U,j,hj,_,hjg,hg'⟩ := hg
  let Z := (Set.range (j ≫ g))ᶜ
  have hZ : IsClosed Z := (j ≫ g).isOpenEmbedding.isOpen_range.isClosed_compl
  have hn : Z ≠ Set.univ := by
    intro h
    have hem : Set.range (j ≫ g) = ∅ := by
      exact Set.eq_empty_iff_forall_notMem.mpr (fun y => show y ∈ Z from h.symm ▸ Set.mem_univ y)
    have hd := (j ≫ g).denseRange
    rw [denseRange_iff_closure_range,hem,closure_empty] at hd
    exact Set.empty_ne_univ hd
  obtain ⟨a,ha,h⟩ := Model.pull_closed i Z hZ hn
  have hr : Set.range (restrictChart a ≫ i) ⊆ Set.range (j ≫ g) := by
    rintro _ ⟨x,rfl⟩
    by_contra hx
    have hm := h (restrictChart a x) hx
    have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a
    exact (show PrimeSpectrum (Localization.Away a) from x).isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ hm hu)
  refine ⟨a,ha,IsOpenImmersion.lift (j ≫ g) (restrictChart a ≫ i) hr ≫ j,inferInstance,?_⟩
  rw [Category.assoc,IsOpenImmersion.lift_fac]

omit [IsDomain R] in
theorem localize_embedding (ι : R →+* Ω) (hι : Function.Injective ι) (a : R) (ha : a ≠ 0) :
    ∃ η : Localization.Away a →+* Ω, Function.Injective η ∧
      ∀ b, η (algebraMap R (Localization.Away a) b) = ι b := by
  have hu : IsUnit (ι a) := isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hι).mpr ha)
  let η : Localization.Away a →+* Ω := IsLocalization.Away.lift a hu
  have h (b) : η (algebraMap R (Localization.Away a) b) = ι b :=
    IsLocalization.Away.lift_eq a hu _
  refine ⟨η,?_,h⟩
  rw [IsLocalization.injective_iff_map_algebraMap_eq (.powers a)]
  intro x y
  rw [h,h,hι.eq_iff]
  exact ⟨fun e => hι (by rw [← h,← h,e]),congrArg _⟩

variable [Finite I] (π : X ⟶ sp K) (q : I → (X ⟶ T))
    (j : I → (sp (Polynomial ℤ) ⟶ T)) [∀ b, IsOpenImmersion (j b)]
    (u : I → R) (hq : ∀ b, i ≫ q b = atValue (u b) ≫ j b)

include hq in
theorem resolve (setup : Setup) (hπ : OAI.NumberTheory.Vojta.Projective π) :
    ∃ (Y : Scheme.{0}) (g : Y ⟶ X) (a : R) (_ : a ≠ 0)
        (k : sp (Localization.Away a) ⟶ Y) (D : Y.IdealSheafData),
      AlgebraicGeometry.IsIntegral Y ∧ Smooth (g ≫ π) ∧ IsProper (g ≫ π) ∧
      OAI.NumberTheory.Vojta.Projective (g ≫ π) ∧ Birat g ∧
      IsOpenImmersion k ∧ k ≫ g = restrictChart a ≫ i ∧
      HasSimpleNormalCrossings D ∧ (D.support : Set Y) = (commonOpen (fun b => g ≫ q b) j)ᶜ ∧
      ∀ b, k ≫ g ≫ q b = atValue (algebraMap R (Localization.Away a) (u b)) ≫ j b := by
  let Z := (commonOpen q j)ᶜ
  have hZ : IsClosed Z := (open_common q j).isClosed_compl
  have hn : Z ≠ Set.univ := by
    intro h
    let x := genericPoint (sp R)
    have hx : i x ∈ Z := h.symm ▸ Set.mem_univ _
    apply hx
    intro b
    exact ⟨atValue (u b) x,congrArg (fun f : sp R ⟶ T => f x) (hq b).symm⟩
  obtain ⟨Y,g,⟨hY,hsm,hp,hg,hD⟩,_⟩ := (setup.projective π hπ).resolution Z hZ hn
  obtain ⟨a,ha,k,hk,he⟩ := shrink i g hg
  refine ⟨Y,g,a,ha,k,vanishing (g ⁻¹' Z),hY,hsm,(setup.projective _ hp).proper,hp,hg,hk,
    he,hD,?_,?_⟩
  · change closure (g ⁻¹' Z) = _
    rw [(hZ.preimage g.continuous).closure_eq]
    rfl
  intro b
  rw [← Category.assoc,he,Category.assoc,hq,← Category.assoc]
  exact congrArg (· ≫ j b) (atValue_map _ _)

end RPH.ModelHeight
