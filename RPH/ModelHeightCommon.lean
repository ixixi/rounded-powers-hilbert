module

public import RPH.ModelHeightArithmetic

@[expose] public section


/-! One common proper model for two arbitrary integral line models
and finitely many prescribed maps to the projective line. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] ProjectiveLine.proper
variable {K I : Type} [Field K] [NumberField K] {X : Scheme.{0}} {π : X ⟶ sp K}
    {L B : X.Modules}

theorem relative_model (d : Metric π L) (b : Metric π B) :
    ∃ (N : Arithmetic π) (g : N.Y ⟶ d.m.Y) (i : N.Y ⟶ b.m.Y),
      N.j ≫ g = d.m.j ∧ N.j ≫ i = b.m.j := by
  let f := pullback.lift d.m.j b.m.j (d.m.genericFibre.w.trans b.m.genericFibre.w.symm)
  let p := pullback.fst d.m.base b.m.base
  have he : f ≫ p = d.m.j := by simp [f,p]
  obtain ⟨hf,hm,hc⟩ := integers_generic K
  have ph := d.m.genericFibre
  have : Flat d.m.j := by rw [← ph.isoPullback_hom_fst]; infer_instance
  have : QuasiCompact d.m.j := by rw [← ph.isoPullback_hom_fst]; infer_instance
  have : Mono d.m.j := ph.mono_fst_of_mono
  have : IsProper b.m.base := b.m.proper
  have : IsProper d.m.base := d.m.proper
  have : QuasiCompact (f ≫ p) := by rw [he]; infer_instance
  have : QuasiCompact f := .of_comp _ p
  have := to_image f
  let g := f.imageι ≫ p
  have hg : IsProper g := by unfold g p; infer_instance
  have ho : f.toImage ≫ g = d.m.j := by rw [show g = _ from rfl,Scheme.Hom.toImage_imageι_assoc,he]
  have hp := recover _ g _ ho
  let N : Arithmetic π :=
    ⟨_,g ≫ d.m.base,inferInstance,f.toImage,by simpa using hp.paste_vert ph⟩
  refine ⟨N,g,f.imageι ≫ pullback.snd d.m.base b.m.base,ho,?_⟩
  change f.toImage ≫ f.imageι ≫ _ = _
  rw [Scheme.Hom.toImage_imageι_assoc]
  simp [f]

theorem common_model [Fintype I] (d : Metric π L) (b : Metric π B)
    (a : I → (X ⟶ ProjectiveLine.line)) :
    ∃ (N : Arithmetic π) (g : N.Y ⟶ d.m.Y) (i : N.Y ⟶ b.m.Y)
      (q : I → (N.Y ⟶ ProjectiveLine.line)),
      N.j ≫ g = d.m.j ∧ N.j ≫ i = b.m.j ∧ ∀ k, N.j ≫ q k = a k := by
  obtain ⟨M,u,v,hu,hv⟩ := relative_model d b
  obtain ⟨hf,hm,hc⟩ := integers_generic K
  have ph := M.genericFibre
  have : Flat M.j := by rw [← ph.isoPullback_hom_fst]; infer_instance
  have : QuasiCompact M.j := by rw [← ph.isoPullback_hom_fst]; infer_instance
  have : Mono M.j := ph.mono_fst_of_mono
  obtain ⟨Z,i,g,hg,hp,hq⟩ := graphs M.j a Finset.univ
  have : IsProper M.base := M.proper
  let N : Arithmetic π := ⟨Z,g ≫ M.base,inferInstance,i,by simpa using hp.paste_vert ph⟩
  choose q he using fun k => hq k (Finset.mem_univ _)
  exact ⟨N,g ≫ u,g ≫ v,q,
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ u) hp.w).trans (by simpa using hu)),
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ v) hp.w).trans (by simpa using hv)),he⟩

end RPH.ModelHeight
