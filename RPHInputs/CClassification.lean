module

public import RPH.SplitComparison
public import TauCetiRPH.Monodromy

@[expose] public section


/-! Transport the existing monodromy functor and its fullness theorem to the
based finite actions used by the comparison interface. -/

noncomputable section
open CategoryTheory
namespace RPH.Splitting.Complex
variable {E F X : Type} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace X]
  {p : E → X} {q : F → X}

def sheets (hp : IsCoveringMap p) (x : X) (h : (p ⁻¹' {x}).Finite) :
    Sheets (FundamentalGroup X x) := ⟨_, h.fintype, hp.monodromyPerm x⟩

theorem constantMatches (hp : IsCoveringMap p) (x : X) (h : (p ⁻¹' {x}).Finite)
    (ι : Type) [Fintype ι] (s : ι → C(X,E)) (hs : ∀ i y, p (s i y) = y)
    (hb : Function.Bijective (fun i => (⟨s i x, hs i x⟩ : p ⁻¹' {x}))) :
    (sheets hp x h).Matches (Sheets.constant _ ι) := by
  let e := Equiv.ofBijective _ hb
  refine ⟨e.symm, fun γ z => ?_⟩
  obtain ⟨i, rfl⟩ := e.surjective z
  exact congrArg e.symm (hp.monodromy_section (s i).continuous (hs i) γ.asHom)

theorem pullMatches (hp : IsCoveringMap p) (hq : IsCoveringMap q) (x : X)
    (h : (p ⁻¹' {x}).Finite) (k : (q ⁻¹' {x}).Finite)
    (f : C(X,X)) (hf : f x = x) (g : C(E,F)) (hg : q ∘ g = f ∘ p)
    (d : (p ⁻¹' {x}) ≃ (q ⁻¹' {x})) (hd : ∀ z : p ⁻¹' {x}, g z = d z) :
    (sheets hp x h).Matches ((sheets hq x k).restrict (FundamentalGroup.mapOfEq f hf)) := by
  refine ⟨d, fun γ z => Subtype.ext ?_⟩
  exact (hd _).symm.trans (hp.coe_monodromy_mapOfEq hq hg hf γ z (d z) (hd z)).symm

/-- The object of the connected fundamental groupoid selected by the base
point carries exactly the action in the comparison interface. -/
theorem matchesIso [PathConnectedSpace X] (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (x : X) (h : (p ⁻¹' {x}).Finite) (k : (q ⁻¹' {x}).Finite)
    (hm : (sheets hp x h).Matches (sheets hq x k)) :
    Nonempty (hp.monodromyFunctor ≅ hq.monodromyFunctor) := by
  obtain ⟨d, hd⟩ := hm
  let e : (p ⁻¹' {x}) ≃ (q ⁻¹' {x}) := d
  let u := TauCeti.Groupoid.singleObjEquivalence (FundamentalGroupoid.mk x)
    (fun y => ⟨Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x y.as)⟩)
  refine ⟨(u.congrLeft (E := Type)).inverse.preimageIso ?_⟩
  change u.functor ⋙ hp.monodromyFunctor ≅ u.functor ⋙ hq.monodromyFunctor
  refine NatIso.ofComponents (fun _ => e.toIso) ?_
  intro a b γ
  apply ConcreteCategory.hom_ext
  intro z
  exact hd γ z

/-- Apply the existing fullness theorem to the two directions of the
natural isomorphism. The two inverse laws are the component inverse laws. -/
theorem homeoOfIso [LocallyPathConnectedSpace X]
    (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (i : hp.monodromyFunctor ≅ hq.monodromyFunctor) :
    ∃ σ : E ≃ₜ F, q ∘ σ = p := by
  obtain ⟨f,hf,hα⟩ := hp.exists_map_of_monodromyNatTrans hq i.hom
  obtain ⟨g,hg,hβ⟩ := hq.exists_map_of_monodromyNatTrans hp i.inv
  have hleft : Function.LeftInverse g f := by
    intro z
    have he := (i.app (FundamentalGroupoid.mk (p z))).toEquiv.left_inv ⟨z,rfl⟩
    change i.inv.app _ (i.hom.app _ _) = _ at he
    rw [← hα, ← hβ] at he
    exact congrArg Subtype.val he
  have hright : Function.RightInverse g f := by
    intro z
    have he := (i.app (FundamentalGroupoid.mk (q z))).toEquiv.right_inv ⟨z,rfl⟩
    change i.hom.app _ (i.inv.app _ _) = _ at he
    rw [← hα, ← hβ] at he
    exact congrArg Subtype.val he
  exact ⟨⟨⟨f,g,hleft,hright⟩,f.continuous,g.continuous⟩,hf⟩

end RPH.Splitting.Complex

