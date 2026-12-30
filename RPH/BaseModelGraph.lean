module

public import RPH.BaseModelCore

@[expose] public section


/-! Adding a map to a projective parameter model to the simultaneous
graph before resolving. The defining ideal vanishes on the whole graph
because it vanishes on the dense affine chart. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Vojta
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {K R I J H : Type} [Field K] [CharZero K] [CommRing R] [IsDomain R] [Algebra K R]
    {X B : Scheme.{0}} [Finite I] [Finite J] [Finite H]

theorem add_base_graph (π : X ⟶ sp K) (hp : OAI.NumberTheory.Vojta.Projective π)
    (i : sp R ⟶ X) [IsOpenImmersion i] (hi : i ≫ π = spMap (algebraMap K R))
    (setup : Setup) (σ : B ⟶ sp K) (hσ : OAI.NumberTheory.Vojta.Projective σ)
    (p : sp R ⟶ B) (he : p ≫ σ = spMap (algebraMap K R)) :
    ∃ (Y : Scheme.{0}) (g : Y ⟶ X) (k : sp R ⟶ Y) (q : Y ⟶ B),
      AlgebraicGeometry.IsIntegral Y ∧ OAI.NumberTheory.Vojta.Projective (g ≫ π) ∧
      IsOpenImmersion k ∧ k ≫ g = i ∧ k ≫ q = p ∧ q ≫ σ = g ≫ π := by
  obtain ⟨L,hL,t,ht⟩ := hσ
  obtain ⟨Y,g,k,w,hY,hg,hk,hi',hw⟩ := add_graph π hp i hi setup (p ≫ t)
  let s := prod.lift σ t
  let r := prod.lift (g ≫ π) w
  have h : k ≫ r = p ≫ s := by
    unfold r s
    apply prod.hom_ext
    · rw [Category.assoc,prod.lift_fst,← Category.assoc,hi',hi,Category.assoc,prod.lift_fst,he]
    · rw [Category.assoc,prod.lift_snd,hw,Category.assoc,prod.lift_snd]
  have : IsDominant k := ⟨k.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have := IsSchemeTheoreticallyDominant.of_isDominant k
  have hk' : s.ker ≤ r.ker := by
    have h' := p.le_ker_comp s
    rwa [← h,Scheme.Hom.ker_comp,k.ker_eq_bot,Scheme.IdealSheafData.map_bot] at h'
  have : IsClosedImmersion s := ht
  let q := IsClosedImmersion.lift s r hk'
  have hq : q ≫ s = r := IsClosedImmersion.lift_fac s r hk'
  refine ⟨Y,g,k,q,hY,hg,hk,hi',?_,?_⟩
  · rw [← cancel_mono s,Category.assoc,hq,h]
  · have h' := congrArg (· ≫ prod.fst) hq
    rwa [Category.assoc,show s ≫ prod.fst = σ from prod.lift_fst _ _,
      show r ≫ prod.fst = _ from prod.lift_fst _ _] at h'

variable [Algebra.FiniteType K R]

set_option maxHeartbeats 800000 in
theorem smooth_model_over (setup : Setup) (hi : Immersions K)
    (u : I → R) (extra : H → R) (j : sp (Polynomial ℤ) ⟶ projectiveSpace J)
    [IsOpenImmersion j] (σ : B ⟶ sp K) (hσ : OAI.NumberTheory.Vojta.Projective σ)
    (p : sp R ⟶ B) (he : p ≫ σ = spMap (algebraMap K R)) :
    ∃ (Y : Scheme.{0}) (π : Y ⟶ sp K) (a : R) (_ : a ≠ 0)
        (k : sp (Localization.Away a) ⟶ Y) (q : I → (Y ⟶ projectiveSpace J))
        (D : Y.IdealSheafData) (b : Y ⟶ B),
      AlgebraicGeometry.IsIntegral Y ∧ Smooth π ∧ IsProper π ∧
      OAI.NumberTheory.Vojta.Projective π ∧ IsOpenImmersion k ∧
      k ≫ π = spMap (algebraMap K (Localization.Away a)) ∧
      b ≫ σ = π ∧ k ≫ b = restrictChart a ≫ p ∧
      HasSimpleNormalCrossings D ∧ D.radical = D ∧
      (D.support : Set Y) = (commonOpen q (fun _ => j))ᶜ ∧
      (∀ i, k ≫ q i = atValue (algebraMap R (Localization.Away a) (u i)) ≫ j) ∧
      ∀ w, ∃ t : Y ⟶ projectiveSpace J,
        k ≫ t = atValue (algebraMap R (Localization.Away a) (extra w)) ≫ j := by
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite H
  obtain ⟨n,t,ht⟩ := hi R
  obtain ⟨X,π,i,hX,hπ,hi',he'⟩ := compactify t ht
  obtain ⟨Z,τ,m,hZ,hτ,hm,hk,hq⟩ :=
    add_graphs π hπ i he' setup (fun b => atValue (Sum.elim u extra b) ≫ j) Finset.univ
  obtain ⟨W,d,r,b,hW,hd,hr,hrd,hrb,hb⟩ := add_base_graph τ hτ m hk setup σ hσ p he
  choose q hq' using fun i => hq (.inl i) (Finset.mem_univ _)
  have h (i) : r ≫ d ≫ q i = atValue (u i) ≫ j := by
    rw [← Category.assoc,hrd]
    exact hq' i
  let Z₀ := (commonOpen (fun i => d ≫ q i) (fun _ => j))ᶜ
  have hc : IsClosed Z₀ := (open_common _ _).isClosed_compl
  have hn : Z₀ ≠ Set.univ := by
    intro e
    let x := genericPoint (sp R)
    have hx : r x ∈ Z₀ := e.symm ▸ Set.mem_univ _
    apply hx
    intro i
    exact ⟨atValue (u i) x,congrArg (fun f : sp R ⟶ projectiveSpace J => f x) (h i).symm⟩
  obtain ⟨Y,g,⟨hY,hsm,hpr,hg,hD⟩,_⟩ := (setup.projective _ hd).resolution Z₀ hc hn
  obtain ⟨a,ha,k,hk',hk''⟩ := shrink r g hg
  let D := vanishing (g ⁻¹' Z₀)
  have hrad : D.radical = D := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_support]
    rfl
  have hbd : (D.support : Set Y) = g ⁻¹' Z₀ := by
    change closure (g ⁻¹' Z₀) = _
    exact (hc.preimage g.continuous).closure_eq
  refine ⟨Y,g ≫ d ≫ τ,a,ha,k,fun i => g ≫ d ≫ q i,D,g ≫ b,hY,hsm,
    (setup.projective _ hpr).proper,hpr,hk',?_,?_,?_,hD,hrad,hbd,?_,?_⟩
  · rw [← Category.assoc,hk'',Category.assoc,← Category.assoc r,hrd,hk,restrictChart,
      spMap,spMap,← Spec.map_comp,← CommRingCat.ofHom_comp,← IsScalarTower.algebraMap_eq]
  · rw [Category.assoc,hb]
  · rw [← Category.assoc,hk'',Category.assoc,hrb]
  · intro i
    rw [← Category.assoc,hk'',Category.assoc,h,← Category.assoc]
    exact congrArg (· ≫ j) (atValue_map _ _)
  intro w
  obtain ⟨v,hv'⟩ := hq (.inr w) (Finset.mem_univ _)
  refine ⟨g ≫ d ≫ v,?_⟩
  rw [← Category.assoc,hk'',Category.assoc,← Category.assoc r,hrd,hv',← Category.assoc]
  exact congrArg (· ≫ j) (atValue_map _ _)

end RPH.ModelHeight
