module

public import RPH.ModelHeightCommon

@[expose] public section


/-! Common reduction for two logarithmic metrics and the metric of the base twist. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] ProjectiveLine.proper
variable {K I : Type} [Field K] [NumberField K] {X : Scheme.{0}} {π : X ⟶ sp K}
    {L B : X.Modules}

theorem extend_arithmetic (d : Arithmetic π) (b : Metric π B) :
    ∃ (N : Arithmetic π) (g : N.Y ⟶ d.Y) (i : N.Y ⟶ b.m.Y),
      N.j ≫ g = d.j ∧ N.j ≫ i = b.m.j := by
  let f := pullback.lift d.j b.m.j (d.genericFibre.w.trans b.m.genericFibre.w.symm)
  let p := pullback.fst d.base b.m.base
  have he : f ≫ p = d.j := by simp [f,p]
  obtain ⟨hf,hm,hc⟩ := integers_generic K
  have ph := d.genericFibre
  have : Flat d.j := by rw [← ph.isoPullback_hom_fst]; infer_instance
  have : QuasiCompact d.j := by rw [← ph.isoPullback_hom_fst]; infer_instance
  have : Mono d.j := ph.mono_fst_of_mono
  have : IsProper b.m.base := b.m.proper
  have : IsProper d.base := d.proper
  have : QuasiCompact (f ≫ p) := by rw [he]; infer_instance
  have : QuasiCompact f := .of_comp _ p
  have := to_image f
  let g := f.imageι ≫ p
  have hg : IsProper g := by unfold g p; infer_instance
  have ho : f.toImage ≫ g = d.j := by rw [show g = _ from rfl,Scheme.Hom.toImage_imageι_assoc,he]
  have hp := recover _ g _ ho
  let N : Arithmetic π :=
    ⟨_,g ≫ d.base,inferInstance,f.toImage,by simpa using hp.paste_vert ph⟩
  refine ⟨N,g,f.imageι ≫ pullback.snd d.base b.m.base,ho,?_⟩
  change f.toImage ≫ f.imageι ≫ _ = _
  rw [Scheme.Hom.toImage_imageι_assoc]
  simp [f]

theorem common_three [Fintype I] {L' : X.Modules} (d : Metric π L) (d' : Metric π L')
    (b : Metric π B) (a : I → (X ⟶ ProjectiveLine.line)) :
    ∃ (N : Arithmetic π) (g : N.Y ⟶ d.m.Y) (g' : N.Y ⟶ d'.m.Y) (i : N.Y ⟶ b.m.Y)
      (q : I → (N.Y ⟶ ProjectiveLine.line)),
      N.j ≫ g = d.m.j ∧ N.j ≫ g' = d'.m.j ∧ N.j ≫ i = b.m.j ∧ ∀ k, N.j ≫ q k = a k := by
  obtain ⟨M,u,v,q,hu,hv,hq⟩ := common_model d b a
  obtain ⟨N,w,g',hw,hg'⟩ := extend_arithmetic M d'
  refine ⟨N,w ≫ u,g',w ≫ v,fun k => w ≫ q k,?_,hg',?_,?_⟩
  · rw [← Category.assoc,hw,hu]
  · rw [← Category.assoc,hw,hv]
  · intro k
    rw [← Category.assoc,hw,hq]

end RPH.ModelHeight
