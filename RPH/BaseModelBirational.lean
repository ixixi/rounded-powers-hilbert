module

public import RPH.BaseModelGeneric

@[expose] public section


/-! A dominant section over an open of a separated map identifies
that open with an open of the source. Spread out the generic section
to obtain birationality over the normalization. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Vojta
open RPH.ModelHeight.Fibre
namespace RPH.ModelHeight.Graph
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {Ω : Type} [Field Ω] {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    [AlgebraicGeometry.IsIntegral Y]

omit [AlgebraicGeometry.IsIntegral X] in
theorem section_open (b : Y ⟶ X) [IsSeparated b] (U : X.Opens)
    (s : U.toScheme ⟶ Y) [IsDominant s] (h : s ≫ b = U.ι) : IsOpenImmersion s := by
  let i := pullback.lift s (𝟙 U.toScheme) (show s ≫ b = 𝟙 _ ≫ U.ι by rw [h,Category.id_comp])
  let j := pullback.fst b U.ι
  let t := pullback.snd b U.ι
  have hj : i ≫ j = s := pullback.lift_fst ..
  have ht : i ≫ t = 𝟙 _ := pullback.lift_snd ..
  have : IsClosedImmersion (i ≫ t) := by rw [ht]; infer_instance
  have : IsClosedImmersion i := IsClosedImmersion.of_comp i t
  have : IsDominant (i ≫ j) := by rw [hj]; infer_instance
  have := IsDominant.of_comp_of_isOpenImmersion i j
  have := isReduced_of_isOpenImmersion j
  have := IsSchemeTheoreticallyDominant.of_isDominant i
  have : IsIso i := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr i.ker_eq_bot
  rw [← hj]
  infer_instance

theorem birational (b : Y ⟶ X) [IsProper b] (q : sp Ω ⟶ Y) [IsDominant q]
    (p : sp Ω ⟶ X) [IsDominant p] (hq : q ≫ b = p)
    (hp : Function.Bijective (evalAt p)) : Birat b := by
  let x := supp p
  let e := Spec.map (Scheme.stalkClosedPointTo p)
  have : IsIso e := isIso_SpecMap_iff.mpr hp
  let φ := inv e ≫ q
  have he : e ≫ φ = q := IsIso.hom_inv_id_assoc _ _
  have hs : φ ≫ b = X.fromSpecStalk x ≫ 𝟙 X := by
    rw [Category.comp_id,← cancel_epi e,← Category.assoc,he,hq]
    exact (Scheme.Spec_stalkClosedPointTo_fromSpecStalk p).symm
  obtain ⟨U,hU,s,hφ,hs'⟩ := spread_out_of_isGermInjective' (𝟙 X) b φ hs
  rw [Category.comp_id] at hs'
  have : IsDominant ((e ≫ U.fromSpecStalkOfMem x hU) ≫ s) := by
    rw [Category.assoc,← hφ,he]
    infer_instance
  have := IsDominant.of_comp (e ≫ U.fromSpecStalkOfMem x hU) s
  have : IsDominant (s ≫ b) := by
    rw [hs']
    exact Opens.isDominant_ι (U.isOpen.dense ⟨x,hU⟩)
  exact ⟨_,s,section_open b U s hs',inferInstance,by rw [hs']; infer_instance,inferInstance⟩

theorem birational_over_normalization (p : sp Ω ⟶ X) [IsDominant p]
    (U : X.Opens) (ha : IsAffineOpen U) (h : supp p ∈ U)
    (halg : let _ := (scalar (evalAt p) U h).toAlgebra
            Algebra.IsAlgebraic Γ(X,U) Ω)
    (b : Y ⟶ p.normalization) [IsProper b] (q : sp Ω ⟶ Y) [IsDominant q]
    (hq : q ≫ b = p.toNormalization) : Birat b :=
  birational b q p.toNormalization hq (normalization_eval p U ha h halg)

end RPH.ModelHeight.Graph
