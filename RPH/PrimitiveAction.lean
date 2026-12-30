module

public import RPH.PointEquation
public import Mathlib.FieldTheory.PrimitiveElement

@[expose] public section


/-! Primitive equations for finite Galois extensions, with both
inclusions of the regular permutation image at good specializations. -/
noncomputable section
open scoped Classical
open Polynomial Filter IntermediateField
namespace RPH.Primitive
variable {K L : Type} [Field K] [Field L] {G : Type} [Group G]

def Regular (G : Type) [Group G] (P : K[X]) : Prop :=
  ∃ e : G ≃ RootSpace P,
    (∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, ∃ g : G, ∀ a : G,
      (e (g*a)).val = σ (e a).val) ∧
    (∀ g : G, ∃ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, ∀ a : G,
      (e (g*a)).val = σ (e a).val)

theorem transport {P : K[X]} {Q : L[X]} (h : Regular G P) (he : SameAction P Q) :
    Regular G Q := by
  obtain ⟨e,ho,hi⟩ := h
  obtain ⟨u,hu,hv⟩ := he
  refine ⟨e.trans u,?_,?_⟩
  · intro τ
    obtain ⟨σ,hσ⟩ := hv τ
    obtain ⟨g,hg⟩ := ho σ
    refine ⟨g,fun a => ?_⟩
    exact (congrArg (fun x => (u x).val) (Subtype.ext (hg a))).trans (hσ (e a))
  intro g
  obtain ⟨σ,hσ⟩ := hi g
  obtain ⟨τ,hτ⟩ := hu σ
  exact ⟨τ,fun a => (congrArg (fun x => (u x).val) (Subtype.ext (hσ a))).trans (hτ (e a))⟩

theorem action [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (x : L)
    (hx : K⟮x⟯ = ⊤) (P : K[X]) (hp : P.Separable) (hd : P.natDegree = Module.finrank K L)
    (he : aeval x P = 0) : Regular (L ≃ₐ[K] L) P := by
  let j := (IsAlgClosed.lift : L →ₐ[K] AlgebraicClosure K)
  let _ := j.toRingHom.toAlgebra
  let _ : IsScalarTower K L (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
  let r (σ : L ≃ₐ[K] L) : RootSpace P :=
    ⟨j (σ x),rootSet_mapsTo (j.comp σ.toAlgHom)
      ((mem_rootSet_of_ne (by intro h; rw [h,natDegree_zero] at hd
                              exact (Module.finrank_pos (R := K) (M := L)).ne hd)).mpr he)⟩
  have hr : Function.Injective r := by
    intro σ τ h
    have hi := (Field.primitive_element_iff_algHom_eq_of_eval' K L
      (fun y => Normal.splits inferInstance y) x).mp hx
    have e : σ.toAlgHom = τ.toAlgHom := hi (j.injective (congrArg Subtype.val h))
    exact AlgEquiv.ext fun y => DFunLike.congr_fun e y
  have hs : Function.Bijective r :=
    (Fintype.bijective_iff_injective_and_card r).mpr ⟨hr,by
      unfold RootSpace
      rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,card_rootSet_eq_natDegree hp (IsAlgClosed.splits _),hd]⟩
  refine ⟨Equiv.ofBijective r hs,?_,?_⟩
  · intro σ
    exact ⟨σ.restrictNormal L,fun g => σ.restrictNormal_commutes L (g x)⟩
  intro g
  exact ⟨g.liftNormal (AlgebraicClosure K),fun a => (g.liftNormal_commutes _ (a x)).symm⟩

end RPH.Primitive

