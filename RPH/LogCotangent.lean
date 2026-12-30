module

public import RPH.LogGeneric
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.RingTheory.Smooth.Field
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.RegularLocalRing.Defs

@[expose] public section


/-! In characteristic zero the conormal map of a residue field of a
formally smooth local algebra is injective. Consequently a minimal
generating family of the maximal ideal extends to local coordinates. -/
noncomputable section
open Module KaehlerDifferential IsLocalRing TensorProduct
namespace RPH.LogForm
variable {K A ι : Type} [Field K] [CharZero K] [CommRing A] [IsLocalRing A]
    [Algebra K A] [Algebra.FormallySmooth K A]
local notation "k" => ResidueField A
local notation "M" => KaehlerDifferential K A
local notation "m" => maximalIdeal A

theorem field_smooth (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] :
    Algebra.FormallySmooth K L := by
  obtain ⟨ι,x,hx⟩ := exists_isTranscendenceBasis' K L
  have := hx.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hx.1

theorem cotangent_embedding :
    ∃ g : CotangentSpace A →ₗ[k] k ⊗[A] M, Function.Injective g ∧
      ∀ z : m, g ((maximalIdeal A).toCotangent z) = 1 ⊗ₜ[A] D K A z.val := by
  have := field_smooth K k
  have hs : Function.Surjective (algebraMap A k) := residue_surjective
  have aux (I : Ideal A) (he : I = RingHom.ker (algebraMap A k)) :
      ∃ l : I.Cotangent →ₗ[A] k ⊗[A] M, Function.Injective l ∧
        ∀ z : I, l (I.toCotangent z) = 1 ⊗ₜ[A] D K A z.val := by
    subst I
    refine ⟨kerCotangentToTensor K A k,?_,fun _ => rfl⟩
    exact (Algebra.FormallySmooth.kerCotangentToTensor_injective_iff hs).mpr inferInstance
  obtain ⟨g,hg,hz⟩ := aux m ker_residue.symm
  exact ⟨LinearMap.extendScalarsOfSurjectiveEquiv hs g,hg,hz⟩

def reducedD (x : A) : k ⊗[A] M := 1 ⊗ₜ[A] D K A x

variable [IsNoetherianRing A]

theorem independent_parameters :
    ∃ z : Fin (finrank k (CotangentSpace A)) → A,
      m = Ideal.span (Set.range z) ∧ LinearIndependent k (reducedD (K := K) ∘ z) := by
  let b := Module.finBasis k (CotangentSpace A)
  obtain ⟨g,hg,hz⟩ := cotangent_embedding (K := K) (A := A)
  choose x hx using fun i => (maximalIdeal A).toCotangent_surjective (b i)
  refine ⟨(maximalIdeal A).subtype ∘ x,?_,?_⟩
  · have h : Submodule.span A (Set.range x) = ⊤ := by
      rw [← CotangentSpace.span_image_eq_top_iff,← Set.range_comp,
        show ((maximalIdeal A).toCotangent ∘ x) = b from funext hx]
      exact b.span_eq
    change m = Submodule.span A (Set.range ((maximalIdeal A).subtype ∘ x))
    rw [Set.range_comp,← Submodule.map_span,h,Submodule.map_top,Submodule.range_subtype]
  · have he : reducedD (K := K) ∘ ((maximalIdeal A).subtype ∘ x) = g ∘ b := by
      funext i
      simp only [Function.comp_apply]
      rw [← hx i,hz]
      rfl
    rw [he]
    exact b.linearIndependent.map' g (LinearMap.ker_eq_bot.mpr hg)

theorem extend_parameters [Fintype ι] (b : Basis ι A M) :
    ∃ (z : ι → A) (bz : Basis ι A M) (e : Fin (finrank k (CotangentSpace A)) ↪ ι),
      (∀ i, bz i = D K A (z i)) ∧ m = Ideal.span (Set.range (z ∘ e)) := by
  classical
  have : Module.Finite A M := Module.Finite.of_basis b
  obtain ⟨x,hx,hi⟩ := independent_parameters (K := K) (A := A)
  have hinj : Function.Injective x := Function.Injective.of_comp hi.injective
  let v := reducedD (K := K) (A := A)
  have hl := (linearIndepOn_range_iff hinj v).mpr hi
  let hu := Set.subset_univ (Set.range x)
  let U := hl.extend hu
  have hs : Submodule.span k (v '' U) = ⊤ := by
    rw [hl.span_image_extend_eq_span_image hu,Set.image_univ]
    change Submodule.span k (Set.range ((TensorProduct.mk A k M 1) ∘ (D K A))) = ⊤
    rw [Set.range_comp,← Submodule.baseChange_span,span_range_derivation,Submodule.baseChange_top]
  let bk : Basis U k (k ⊗[A] M) :=
    Basis.mk (hl.linearIndepOn_extend hu) (by rw [← Set.image_eq_range,hs])
  let τ := bk.indexEquiv (b.baseChange k)
  let z : ι → A := fun i => (τ.symm i).val
  have hs' : Submodule.span A (Set.range (D K A ∘ z)) = ⊤ := by
    refine IsLocalRing.span_eq_top_of_tmul_eq_basis _ (bk.reindex τ) ?_
    intro i
    rw [Basis.reindex_apply]
    unfold bk
    erw [Basis.mk_apply]
    rfl
  let bz := basisOfTopLeSpanOfCardEqFinrank (D K A ∘ z) hs'.ge (finrank_eq_card_basis b).symm
  let g : Fin (finrank k (CotangentSpace A)) → U :=
    fun i => ⟨x i,hl.subset_extend hu (Set.mem_range_self _)⟩
  let e : Fin (finrank k (CotangentSpace A)) ↪ ι :=
    ⟨τ ∘ g,τ.injective.comp (fun _ _ h => hinj (congrArg Subtype.val h))⟩
  refine ⟨z,bz,e,fun i => by simp [bz],?_⟩
  have he : z ∘ e = x := by
    funext i
    change (τ.symm (τ (g i))).val = _
    rw [Equiv.symm_apply_apply]
  rwa [he]

end RPH.LogForm
