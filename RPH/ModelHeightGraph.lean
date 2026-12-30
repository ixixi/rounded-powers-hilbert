module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

@[expose] public section


/-! Proper models of a finite family of coordinate maps via successive
schematic graph closures. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

variable {X Y T Z : Scheme.{0}}

theorem to_image (f : X ⟶ Y) [QuasiCompact f] :
    IsSchemeTheoreticallyDominant f.toImage := by
  constructor
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (fun U : Y.affineOpens => ⟨f.imageι ⁻¹ᵁ U.1, U.2.preimage _⟩)
    (TopologicalSpace.IsOpenCover.comap (iSup_affineOpens_eq_top _) _) fun U => ?_
  simp only [Scheme.Hom.ker_apply,Scheme.IdealSheafData.ideal_bot,Pi.bot_apply]
  rw [← RingHom.injective_iff_ker_eq_bot]
  exact f.toImage_app_injective U

/-- Restricting the closure back to the generic fibre recovers the old
source. The section on that fibre is a closed immersion and remains
schematically dominant by flat base change. -/
theorem recover (i : X ⟶ Z) (g : Z ⟶ Y) (j : X ⟶ Y)
    [QuasiCompact i] [IsSchemeTheoreticallyDominant i] [IsSeparated g]
    [Flat j] [Mono j] (e : i ≫ g = j) : IsPullback i (𝟙 X) g j := by
  let s := pullback.lift i (𝟙 X) (by simp [e] : i ≫ g = 𝟙 X ≫ j)
  have hs : s ≫ pullback.fst g j = i := by simp [s]
  have he : s ≫ pullback.snd g j = 𝟙 X := by simp [s]
  have hp : IsPullback (𝟙 X) s i (pullback.fst g j) :=
    IsPullback.of_horiz_isIso_mono ⟨by rw [hs,Category.id_comp]⟩
  have hsd : IsSchemeTheoreticallyDominant s := .of_isPullback hp
  have : IsClosedImmersion (s ≫ pullback.snd g j) := by rw [he]; infer_instance
  have : IsClosedImmersion s := .of_comp s (pullback.snd g j)
  have : IsIso s := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr hsd.ker_eq_bot
  exact IsPullback.of_iso_pullback ⟨by rw [e,Category.id_comp]⟩ (asIso s) hs he

variable (j : X ⟶ Y) [Flat j] [Mono j] [QuasiCompact j]
    [IsProper (terminal.from T)]

theorem graph (a : X ⟶ T) :
    ∃ (Z : Scheme.{0}) (i : X ⟶ Z) (g : Z ⟶ Y) (b : Z ⟶ T),
      IsProper g ∧ IsPullback i (𝟙 X) g j ∧ i ≫ b = a := by
  let h := terminal.from Y
  let t := terminal.from T
  let f := pullback.lift j a (terminal.hom_ext _ _ : j ≫ h = a ≫ t)
  have he : f ≫ pullback.fst h t = j := by simp [f]
  have : QuasiCompact (f ≫ pullback.fst h t) := by rw [he]; infer_instance
  have : QuasiCompact f := .of_comp _ (pullback.fst h t)
  have := to_image f
  let g := f.imageι ≫ pullback.fst h t
  have hg : IsProper g := by unfold g t; infer_instance
  refine ⟨_, f.toImage, g, f.imageι ≫ pullback.snd h t, hg, recover _ g j ?_, ?_⟩
  · rw [show g = _ from rfl, Scheme.Hom.toImage_imageι_assoc, he]
  · rw [Scheme.Hom.toImage_imageι_assoc]
    simp [f]

theorem graphs {I : Type} (a : I → (X ⟶ T)) (s : Finset I) :
    ∃ (Z : Scheme.{0}) (i : X ⟶ Z) (g : Z ⟶ Y),
      IsProper g ∧ IsPullback i (𝟙 X) g j ∧ ∀ k ∈ s, ∃ b : Z ⟶ T, i ≫ b = a k := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨Y,j,𝟙 Y,inferInstance,IsPullback.of_id_snd,by simp⟩
  | @insert k s hk ih =>
    obtain ⟨Z,i,g,hg,hp,ha⟩ := ih
    have : Flat i := by rw [← hp.isoPullback_hom_fst]; infer_instance
    have : QuasiCompact i := by rw [← hp.isoPullback_hom_fst]; infer_instance
    have : Mono i := hp.mono_fst_of_mono
    obtain ⟨W,w,r,b,hr,hw,hb⟩ := graph i (a k)
    refine ⟨W,w,r ≫ g,inferInstance,by simpa using hw.paste_vert hp,?_⟩
    intro k' h
    rcases Finset.mem_insert.mp h with rfl|h'
    · exact ⟨b,hb⟩
    · obtain ⟨b',he⟩ := ha k' h'
      exact ⟨r ≫ b',by rw [← Category.assoc,hw.w,Category.id_comp,he]⟩

end RPH.ModelHeight
