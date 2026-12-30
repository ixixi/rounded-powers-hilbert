module

public import RPH.ModelHeightPencil

@[expose] public section


/-! One proper model over the ring of integers for all prescribed
maps to the projective line. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open scoped Classical nonZeroDivisors
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] ProjectiveLine.proper
variable {K I : Type} [Field K] [NumberField K] {X : Scheme.{0}} {π : X ⟶ sp K}

structure Arithmetic (π : X ⟶ sp K) where
  Y : Scheme.{0}
  base : Y ⟶ sp (𝓞 K)
  proper : IsProper base
  j : X ⟶ Y
  genericFibre : IsPullback j π base (spMap (algebraMap (𝓞 K) K))

def Arithmetic.model (M : Arithmetic π) (L : M.Y.Modules) (hl : IsLine L) :
    OAI.NumberTheory.Vojta.Model π (pb M.j L) :=
  ⟨M.Y,M.base,M.proper,M.j,M.genericFibre,L,hl,Iso.refl _⟩

theorem integers_generic (K : Type) [Field K] [NumberField K] :
    let f := spMap (algebraMap (𝓞 K) K)
    Flat f ∧ Mono f ∧ QuasiCompact f := by
  let φ := CommRingCat.ofHom (algebraMap (𝓞 K) K)
  have : Epi φ := IsLocalization.epi (𝓞 K)⁰ K
  refine ⟨Flat.SpecMap_iff.mpr ?_,?_,inferInstance⟩
  · exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat K (𝓞 K)⁰)
  · exact inferInstanceAs (Mono (Scheme.Spec.map φ.op))

variable (π : X ⟶ sp K) [IsProper π] [AlgebraicGeometry.IsIntegral X]
    (setup : Setup) (A : Pencil)

include setup A in
theorem arithmetic [Fintype I] (a : I → (X ⟶ ProjectiveLine.line)) :
    ∃ (N : Arithmetic π) (q : I → (N.Y ⟶ ProjectiveLine.line)),
      ∀ k, N.j ≫ q k = a k := by
  let u := specZIsTerminal.from X ≫ atValue (1 : ℤ) ≫ ProjectiveLine.chart
  have hl := (setup.line _).pull u _ A.lineBundle
  obtain ⟨M,_,_⟩ := ((setup.arithmetic π).weil _ hl).model
  obtain ⟨hf,hm,hc⟩ := integers_generic K
  have ph := M.genericFibre
  have : Flat M.j := by rw [← ph.isoPullback_hom_fst]; infer_instance
  have : QuasiCompact M.j := by rw [← ph.isoPullback_hom_fst]; infer_instance
  have : Mono M.j := ph.mono_fst_of_mono
  obtain ⟨Z,i,g,hg,hp,hq⟩ := graphs M.j a Finset.univ
  have : IsProper M.base := M.proper
  let N : Arithmetic π := ⟨Z,g ≫ M.base,inferInstance,i,by simpa using hp.paste_vert ph⟩
  choose q he using fun k => hq k (Finset.mem_univ _)
  exact ⟨N,q,he⟩

end RPH.ModelHeight
