module

public import RPH.ModelHeightResolve
public import RPH.ModelHeightClosure
public import Mathlib.RingTheory.Localization.Away.AdjoinRoot

@[expose] public section


/-! A single smooth projective model extending all of the given coordinates,
with the reduced inverse image of their infinity loci as its SNC boundary. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Vojta
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {K R I J H : Type} [Field K] [CharZero K] [CommRing R] [IsDomain R] [Algebra K R]
    [Algebra.FiniteType K R] [Finite I] [Finite J] [Finite H]

def Immersions (K : Type) [Field K] : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra K R] [Algebra.FiniteType K R],
    ∃ (n : ℕ) (t : sp R ⟶ projectiveSpace (Fin (n+1))),
      IsImmersion (prod.lift (spMap (algebraMap K R)) t)

theorem smooth_model (setup : Setup) (hi : Immersions K)
    (u : I → R) (extra : H → R) (j : sp (Polynomial ℤ) ⟶ projectiveSpace J)
    [IsOpenImmersion j] :
    ∃ (Y : Scheme.{0}) (π : Y ⟶ sp K) (a : R) (_ : a ≠ 0)
        (k : sp (Localization.Away a) ⟶ Y) (q : I → (Y ⟶ projectiveSpace J))
        (D : Y.IdealSheafData),
      AlgebraicGeometry.IsIntegral Y ∧ Smooth π ∧ IsProper π ∧
      OAI.NumberTheory.Vojta.Projective π ∧ IsOpenImmersion k ∧
      k ≫ π = spMap (algebraMap K (Localization.Away a)) ∧
      HasSimpleNormalCrossings D ∧ (D.support : Set Y) = (commonOpen q (fun _ => j))ᶜ ∧
      (∀ b, k ≫ q b = atValue (algebraMap R (Localization.Away a) (u b)) ≫ j) ∧
      ∀ w, ∃ t : Y ⟶ projectiveSpace J,
        k ≫ t = atValue (algebraMap R (Localization.Away a) (extra w)) ≫ j := by
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite H
  obtain ⟨n,t,ht⟩ := hi R
  obtain ⟨X,π,i,hX,hπ,hi',he⟩ := compactify t ht
  obtain ⟨Z,σ,m,hZ,hσ,hm,hk,hq⟩ :=
    add_graphs π hπ i he setup (fun b => atValue (Sum.elim u extra b) ≫ j) Finset.univ
  choose q hq' using fun b => hq (.inl b) (Finset.mem_univ _)
  obtain ⟨Y,g,a,ha,k,D,hY,hsm,hp,hpr,_,hk',hg,hD,hd,hv⟩ :=
    resolve m σ q (fun _ => j) u hq' setup hσ
  refine ⟨Y,g ≫ σ,a,ha,k,fun b => g ≫ q b,D,hY,hsm,hp,hpr,hk',?_,hD,hd,hv,?_⟩
  · rw [← Category.assoc,hg,Category.assoc,hk,restrictChart,spMap,spMap,← Spec.map_comp,
    ← CommRingCat.ofHom_comp,← IsScalarTower.algebraMap_eq K R (Localization.Away a)]
  intro w
  obtain ⟨b,hb⟩ := hq (.inr w) (Finset.mem_univ _)
  refine ⟨g ≫ b,?_⟩
  rw [← Category.assoc,hg,Category.assoc,hb,← Category.assoc]
  exact congrArg (· ≫ j) (atValue_map _ _)

end RPH.ModelHeight
