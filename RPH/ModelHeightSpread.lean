module

public import RPH.ModelHeightGraph
public import RPH.ModelHeightCount
public import Mathlib.Algebra.Category.Ring.Instances

@[expose] public section


/-! Choose one counting model carrying all the given proper coordinate maps. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open scoped Classical nonZeroDivisors
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {K : Type} [Field K] [NumberField K] {X T : Scheme.{0}} {π : X ⟶ sp K}

theorem fraction (S : Finset (Primes K)) : IsFractionRing (integers S) K := by
  apply IsFractionRing.of_field
  intro z
  obtain ⟨x,y,_,he⟩ := IsFractionRing.div_surjective (𝓞 K) z
  exact ⟨algebraMap (𝓞 K) (integers S) x,algebraMap (𝓞 K) (integers S) y,he.symm⟩

theorem generic (S : Finset (Primes K)) :
    let f := spMap (integers S).val.toRingHom
    Flat f ∧ Mono f ∧ QuasiCompact f := by
  have := fraction S
  let φ := CommRingCat.ofHom (algebraMap (integers S) K)
  have : Epi φ := IsLocalization.epi (integers S)⁰ K
  refine ⟨Flat.SpecMap_iff.mpr ?_,?_,inferInstance⟩
  · exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat K (integers S)⁰)
  · exact inferInstanceAs (Mono (Scheme.Spec.map φ.op))

theorem extend_model {I : Type} [Finite I] [IsProper (terminal.from T)]
    (M : CountingModel π) (a : I → (X ⟶ T)) :
    ∃ (N : CountingModel π) (q : I → (N.Y ⟶ T)),
      N.S₀ = M.S₀ ∧ ∀ k, N.j ≫ q k = a k := by
  let _ := Fintype.ofFinite I
  obtain ⟨hf,hm,hc⟩ := generic M.S₀
  have ph := M.genericFibre
  have : Flat M.j := by rw [← ph.isoPullback_hom_fst]; infer_instance
  have : QuasiCompact M.j := by rw [← ph.isoPullback_hom_fst]; infer_instance
  have : Mono M.j := ph.mono_fst_of_mono
  obtain ⟨Z,i,g,hg,hp,hq⟩ := graphs M.j a Finset.univ
  have : IsProper M.model := M.proper
  let N : CountingModel π := ⟨M.S₀,Z,g ≫ M.model,inferInstance,i,
    by simpa using hp.paste_vert ph⟩
  choose q he using fun k => hq k (Finset.mem_univ _)
  exact ⟨N,q,rfl,he⟩

end RPH.ModelHeight
