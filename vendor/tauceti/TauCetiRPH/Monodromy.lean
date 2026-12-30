/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.CategoryTheory.Equivalence

@[expose] public section

/- Selected declarations from TauCeti 0b489ca4d4c3b3b23a5ae00c01836f9b31f255ba.
   Module headers and import paths adapted for Lean 4.35.0. See the accompanying README. -/
section
universe v u

open CategoryTheory

namespace TauCeti.Groupoid

section Category

variable {C : Type u} [Category.{v} C] (x₀ : C)

/-- The functor from the one-object category of the vertex group at `x₀` that sends the unique
object to `x₀` and an endomorphism to itself.

The object and morphism equations hold by `rfl` downstream. -/
def singleObjFunctor : SingleObj (End x₀) ⥤ C :=
  SingleObj.functor (MonoidHom.id (End x₀))

@[simp]
theorem singleObjFunctor_obj (a : SingleObj (End x₀)) : (singleObjFunctor x₀).obj a = x₀ :=
  (rfl)

@[simp]
theorem singleObjFunctor_map (g : End x₀) :
    (singleObjFunctor x₀).map (X := SingleObj.star (End x₀)) (Y := SingleObj.star (End x₀)) g =
      g.asHom :=
  (rfl)

/-- The functor out of the one-object category of the vertex group is fully faithful: on the
single hom-set it is the identity of `End x₀`. -/
def fullyFaithfulSingleObjFunctor : (singleObjFunctor x₀).FullyFaithful where
  preimage f := .of f

instance singleObjFunctor_full : (singleObjFunctor x₀).Full :=
  (fullyFaithfulSingleObjFunctor x₀).full

instance singleObjFunctor_faithful : (singleObjFunctor x₀).Faithful :=
  (fullyFaithfulSingleObjFunctor x₀).faithful

end Category

section Groupoid

variable {C : Type u} [Category.{v} C] [IsGroupoid C] (x₀ : C)

/-- If `x₀` admits a morphism to every object of the groupoid, then every object is isomorphic to
`x₀`, so the functor out of the one-object category is essentially surjective. -/
theorem essSurj_singleObjFunctor (hconn : ∀ x : C, Nonempty (x₀ ⟶ x)) :
    (singleObjFunctor x₀).EssSurj where
  mem_essImage x :=
    let ⟨f⟩ := hconn x
    ⟨SingleObj.star (End x₀), ⟨(asIso f : x₀ ≅ x)⟩⟩

/-- If `x₀` admits a morphism to every object of the groupoid, the functor out of the one-object
category of the vertex group is an equivalence. -/
theorem isEquivalence_singleObjFunctor (hconn : ∀ x : C, Nonempty (x₀ ⟶ x)) :
    (singleObjFunctor x₀).IsEquivalence :=
  haveI := essSurj_singleObjFunctor x₀ hconn
  { }

/-- **A connected groupoid is equivalent to the one-object category of its vertex group.**

The equivalence is induced by `TauCeti.Groupoid.singleObjFunctor`, so it sends the unique object
to `x₀` and an endomorphism to itself. -/
noncomputable def singleObjEquivalence (hconn : ∀ x : C, Nonempty (x₀ ⟶ x)) :
    SingleObj (End x₀) ≌ C :=
  haveI := isEquivalence_singleObjFunctor x₀ hconn
  (singleObjFunctor x₀).asEquivalence

@[simp]
theorem singleObjEquivalence_functor (hconn : ∀ x : C, Nonempty (x₀ ⟶ x)) :
    (singleObjEquivalence x₀ hconn).functor = singleObjFunctor x₀ :=
  (rfl)
end Groupoid
end TauCeti.Groupoid
end
namespace Function
variable {E F G X : Type*} {p : E → X} {q : F → X} {r : G → X}

/-- A map over `X` sends the fibre over `x` into the fibre over `x`. -/
theorem mapsTo_fiber (f : E → F) (hf : q ∘ f = p) (x : X) :
    Set.MapsTo f (p ⁻¹' {x}) (q ⁻¹' {x}) := by
  rw [← hf, Set.preimage_comp]
  exact Set.mapsTo_preimage f _

/-- The restriction of a map over `X` to the fibre over `x`. -/
def fiberMap (f : E → F) (hf : q ∘ f = p) (x : X) : p ⁻¹' {x} → q ⁻¹' {x} :=
  (mapsTo_fiber f hf x).restrict f (p ⁻¹' {x}) (q ⁻¹' {x})

/-- On underlying points, restriction to a fibre applies the original map. -/
@[simp]
theorem fiberMap_apply_coe (f : E → F) (hf : q ∘ f = p) (x : X) (e : p ⁻¹' {x}) :
    (fiberMap f hf x e : F) = f e :=
  (mapsTo_fiber f hf x).val_restrict_apply e

end Function
open CategoryTheory
open unitInterval

namespace IsCoveringMap

section

variable {E F X : Type*} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace X]
  {p : E → X} {q : F → X}

/-- A map between covering spaces over the same base intertwines monodromy along every path. -/
@[simp]
theorem fiberMap_monodromy (hp : _root_.IsCoveringMap p)
    (hq : _root_.IsCoveringMap q) (f : C(E, F)) (hf : q ∘ f = p)
    {x y : X} (a : Path.Homotopic.Quotient x y) (e : p ⁻¹' {x}) :
    Function.fiberMap f hf y (hp.monodromy a e) =
      hq.monodromy a (Function.fiberMap f hf x e) := by
  symm
  -- `Function.fiberMap` is not exposed, so its values do not reduce here. Put both fibre points
  -- in constructor form via `fiberMap_apply_coe` first, so the lifted path's endpoints match
  -- `monodromy_eq_of_map_eq` by projection alone.
  have h₁ : Function.fiberMap f hf x e = ⟨f e, Function.mapsTo_fiber f hf x e.property⟩ :=
    Subtype.ext (Function.fiberMap_apply_coe f hf x e)
  have h₂ : Function.fiberMap f hf y (hp.monodromy a e) =
      ⟨f (hp.monodromy a e), Function.mapsTo_fiber f hf y (hp.monodromy a e).property⟩ :=
    Subtype.ext (Function.fiberMap_apply_coe f hf y (hp.monodromy a e))
  rw [h₁, h₂]
  let Γ := hp.liftPathQuotient a e
  let q' : C(F, X) := ⟨q, hq.continuous⟩
  let p' : C(E, X) := ⟨p, hp.continuous⟩
  have hcomp : q'.comp f = p' := by
    ext z
    exact congrFun hf z
  apply hq.monodromy_eq_of_map_eq (Γ.map f)
  -- Expose the mapped lifted path so the commuting triangle can rewrite its composite map.
  change (Γ.map f).map q' = _
  rw [← Path.Homotopic.Quotient.map_comp]
  -- The goal and `map_liftPathQuotient` differ only in whether the projection is spelled
  -- `q'.comp f` or `p'`, which is `hcomp` — but in a position whose *type* depends on it. Neither
  -- `convert` nor `congr!` descends through that (both stop at an `Iff` between the two
  -- equations), and `rw` cannot build the motive, so transport along `hcomp` directly.
  -- `q'.comp f` and `p'` differ by `hcomp`, but in a *type index*: `Γ.map u` has type
  -- `Path.Homotopic.Quotient (u ↑e) (u ↑(hp.monodromy a e))`.  No `Eq`-rewrite can abstract that,
  -- which is why `rw`, `simp` and `convert` all stall here.  `HEq` is heterogeneous, so its motive
  -- stays type-correct across the change; take the step there and return to `Eq` at the end, once
  -- both sides have the same type again.
  refine eq_of_heq (HEq.trans (show HEq (Γ.map (q'.comp f)) (Γ.map p') by rw [hcomp]) ?_)
  rw [hp.map_liftPathQuotient a e]
  exact (Path.Homotopic.Quotient.cast_heq _ _).trans (Path.Homotopic.Quotient.cast_heq _ _).symm

/-- Monodromy along the image of a path under a map `g` carries the value at the start of the path
of a continuous lift `s` of `g` through the covering to its value at the end: the lift lifts the
image path. For `g` the identity this is `IsCoveringMap.monodromy_section`. -/
theorem monodromy_map_of_lift (hp : _root_.IsCoveringMap p) {Y : Type*} [TopologicalSpace Y]
    {g : C(Y, X)} {s : Y → E} (hs : Continuous s) (hps : ∀ y, s y ∈ p ⁻¹' {g y}) {y y' : Y}
    (a : Path.Homotopic.Quotient y y') :
    hp.monodromy (a.map g) ⟨s y, hps y⟩ = ⟨s y', hps y'⟩ := by
  induction a using Path.Homotopic.Quotient.ind with | mk γ => ?_
  rw [← Path.Homotopic.Quotient.mk_map]
  refine Subtype.ext ((hp.monodromy_eq_apply_one (γ := γ.map g.continuous)
    (Γ := ⟨s ∘ γ, hs.comp γ.continuous⟩)
    (funext fun t ↦ Set.mem_singleton_iff.1 (hps (γ t))) ?_).trans ?_) <;> simp

/-- Monodromy along a path carries the value of a continuous section of the covering at the start
of the path to its value at the end: the section lifts the path. -/
theorem monodromy_section (hp : _root_.IsCoveringMap p) {s : X → E}
    (hs : Continuous s) (hps : ∀ x, s x ∈ p ⁻¹' {x}) {x y : X} (a : Path.Homotopic.Quotient x y) :
    hp.monodromy a ⟨s x, hps x⟩ = ⟨s y, hps y⟩ := by
  have h := hp.monodromy_map_of_lift (g := ContinuousMap.id X) hs hps a
  induction a using Path.Homotopic.Quotient.ind with | mk γ => ?_
  rw [← Path.Homotopic.Quotient.mk_map] at h
  -- `γ.map (ContinuousMap.id X).continuous` is `γ` up to eta for the structure `Path`.
  exact h

end

section

universe u v

variable {E F G : Type u} {X : Type v}
  [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G] [TopologicalSpace X]
  {p : E → X} {q : F → X} {r : G → X}

/-- A continuous map of covering spaces over `X` induces a natural transformation between
their monodromy functors. Its component over `x` is the restriction of `f` to the fibre over
`x`. -/
def monodromyNatTrans
    (hp : _root_.IsCoveringMap p) (hq : _root_.IsCoveringMap q)
    (f : C(E, F)) (hf : q ∘ f = p) : hp.monodromyFunctor ⟶ hq.monodromyFunctor where
  app x := ↾(Function.fiberMap f hf x.as)
  naturality {x y} a := by
    ext e
    -- The naturality square in `Type` unfolds pointwise to monodromy equivariance.
    change Function.fiberMap f hf y.as (hp.monodromy a e) =
      hq.monodromy a (Function.fiberMap f hf x.as e)
    exact IsCoveringMap.fiberMap_monodromy hp hq f hf a e

/-- On a fibre, the natural transformation induced by a map of covers applies that map to the
underlying point. -/
@[simp]
theorem monodromyNatTrans_app (hp : _root_.IsCoveringMap p)
    (hq : _root_.IsCoveringMap q) (f : C(E, F)) (hf : q ∘ f = p)
    (x : X) :
    (IsCoveringMap.monodromyNatTrans hp hq f hf).app (FundamentalGroupoid.mk x) =
      ↾(Function.fiberMap f hf x) :=
  (rfl)

end

section BaseMap

variable {E F X Y : Type*} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace X]
  [TopologicalSpace Y] {p : E → X} {q : F → Y}

/-- A map of covering spaces lying over a continuous map of bases carries monodromy along a path
to monodromy along its image: if `q ∘ g = f ∘ p`, the lift of `f ∘ γ` starting at `g e` ends at
`g` applied to the end of the lift of `γ` starting at `e`. -/
theorem coe_monodromy_map (hp : _root_.IsCoveringMap p)
    (hq : _root_.IsCoveringMap q) {g : C(E, F)} {f : C(X, Y)} (hgf : q ∘ g = f ∘ p)
    {x y : X} (a : Path.Homotopic.Quotient x y) (e : p ⁻¹' {x}) (e' : q ⁻¹' {f x})
    (he : g e = e') :
    (hq.monodromy (a.map f) e' : F) = g (hp.monodromy a e) := by
  induction a using Path.Homotopic.Quotient.ind with | mk γ => ?_
  have hΓ := hp.liftPath_lifts γ.toContinuousMap e (γ.source.trans e.property.symm)
  rw [← Path.Homotopic.Quotient.mk_map,
    hq.monodromy_eq_apply_one
      (Γ := g.comp (hp.liftPath γ.toContinuousMap e (γ.source.trans e.property.symm))) ?_
      (by simpa [hp.liftPath_zero] using he),
    hp.monodromy_eq_apply_one hΓ (hp.liftPath_zero ..), ContinuousMap.comp_apply]
  funext t
  simpa using (congrFun hgf _).trans (congrArg f (congrFun hΓ t))

/-- A map of covering spaces lying over a based continuous map of bases intertwines the
monodromy actions of the fundamental groups: if `q ∘ g = f ∘ p`, the monodromy of the image of a
loop class `γ` at `g e` is `g` applied to the monodromy of `γ` at `e`. -/
theorem coe_monodromy_mapOfEq (hp : _root_.IsCoveringMap p)
    (hq : _root_.IsCoveringMap q) {g : C(E, F)} {f : C(X, Y)} (hgf : q ∘ g = f ∘ p)
    {x : X} {y : Y} (h : f x = y) (γ : FundamentalGroup X x) (e : p ⁻¹' {x})
    (e' : q ⁻¹' {y}) (he : g e = e') :
    (hq.monodromy (FundamentalGroup.mapOfEq f h γ).asHom e' : F) =
      g (hp.monodromy γ.asHom e) := by
  subst h
  rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
  exact hp.coe_monodromy_map hq hgf γ.asHom e e' he

end BaseMap

end IsCoveringMap
open CategoryTheory
open Topology
open unitInterval

universe u v

section

variable {E F : Type u} {X : Type v}
  [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace X]
  {p : E → X} {q : F → X}

/-- Monodromy along a path contained in the base-side domain of a local inverse carries each
endpoint in its sheet to the other endpoint. -/
private theorem _root_.IsCoveringMap.monodromy_eq_of_path_in_sheet (hp : _root_.IsCoveringMap p)
    (φ : OpenPartialHomeomorph X E) (hφ : ⇑φ.symm = p) {a b : X} (γ : Path a b)
    (hγ : ∀ t, γ t ∈ φ.source) (e : p ⁻¹' {a}) (z : p ⁻¹' {b})
    (he : (e : E) ∈ φ.target) (hz : (z : E) ∈ φ.target) :
    hp.monodromy (Path.Homotopic.Quotient.mk γ) e = z := by
  have he_base : p e = a := by
    simpa only [Set.mem_preimage, Set.mem_singleton_iff] using e.property
  have hz_base : p z = b := by
    simpa only [Set.mem_preimage, Set.mem_singleton_iff] using z.property
  have key : ∀ w : E, w ∈ φ.target → w = φ (p w) := fun w hw ↦ by
    rw [← congrFun hφ w]
    exact (φ.right_inv hw).symm
  have heq : (e : E) = φ a := (key e he).trans (congrArg φ he_base)
  have hzq : (z : E) = φ b := (key z hz).trans (congrArg φ hz_base)
  let Γ : Path (e : E) z :=
    (γ.map' (φ.continuousOn.mono fun _ hy ↦ by
      obtain ⟨t, rfl⟩ := hy
      exact hγ t)).cast heq hzq
  apply hp.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk Γ)
  -- Expose the projected lift as a path-class equality so `mk_map` and `mk_cast` apply.
  change (Path.Homotopic.Quotient.mk Γ).map ⟨p, hp.continuous⟩ =
    (Path.Homotopic.Quotient.mk γ).cast he_base hz_base
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  apply congrArg Path.Homotopic.Quotient.mk
  ext t
  exact (congrFun hφ (φ (γ t))).symm.trans (φ.left_inv (hγ t))

/-- The pointwise map of total spaces forced by a natural transformation of monodromy
functors. -/
private noncomputable def _root_.IsCoveringMap.mapOfNatTrans (hp : _root_.IsCoveringMap p)
    (hq : _root_.IsCoveringMap q) (α : hp.monodromyFunctor ⟶ hq.monodromyFunctor) : E → F :=
  fun e ↦ ((α.app (FundamentalGroupoid.mk (p e))) ⟨e, rfl⟩).val

/-- The pointwise map defined by a monodromy transformation lies over the base. -/
private theorem _root_.IsCoveringMap.proj_mapOfNatTrans (hp : _root_.IsCoveringMap p)
    (hq : _root_.IsCoveringMap q) (α : hp.monodromyFunctor ⟶ hq.monodromyFunctor) (e : E) :
    q (IsCoveringMap.mapOfNatTrans hp hq α e) = p e :=
  ((α.app (FundamentalGroupoid.mk (p e))) ⟨e, rfl⟩).property

/-- The defining pointwise equation for the map forced by a monodromy transformation. -/
private theorem _root_.IsCoveringMap.mapOfNatTrans_apply (hp : _root_.IsCoveringMap p)
    (hq : _root_.IsCoveringMap q) (α : hp.monodromyFunctor ⟶ hq.monodromyFunctor) (e : E) :
    α.app (FundamentalGroupoid.mk (p e)) ⟨e, rfl⟩ =
      ⟨IsCoveringMap.mapOfNatTrans hp hq α e, IsCoveringMap.proj_mapOfNatTrans hp hq α e⟩ :=
  rfl

/-- Naturality along a path inside the base-side domains of two sheets identifies the forced map
with the target sheet's local inverse composed with the source projection. -/
private theorem _root_.IsCoveringMap.mapOfNatTrans_eq_of_path_in_sheets
    (hp : _root_.IsCoveringMap p) (hq : _root_.IsCoveringMap q)
    (α : hp.monodromyFunctor ⟶ hq.monodromyFunctor)
    (φp : OpenPartialHomeomorph X E) (φq : OpenPartialHomeomorph X F)
    (hφp : ⇑φp.symm = p) (hφq : ⇑φq.symm = q) {e z : E} (γ : Path (p e) (p z))
    (hγφp : ∀ t, γ t ∈ φp.source) (hγφq : ∀ t, γ t ∈ φq.source)
    (heφp : e ∈ φp.target) (hzφp : z ∈ φp.target)
    (hfeφq : IsCoveringMap.mapOfNatTrans hp hq α e ∈ φq.target) :
    IsCoveringMap.mapOfNatTrans hp hq α z = φq (p z) := by
  let f : E → F := IsCoveringMap.mapOfNatTrans hp hq α
  have hqfe : q (f e) = p e := IsCoveringMap.proj_mapOfNatTrans hp hq α e
  have hpzφq : p z ∈ φq.source := by simpa using hγφq 1
  have hgz : q (φq (p z)) = p z := by
    rw [← hφq]
    exact φq.left_inv hpzφq
  let e' : p ⁻¹' {p e} := ⟨e, rfl⟩
  let z' : p ⁻¹' {p z} := ⟨z, rfl⟩
  have hpmono : hp.monodromy (Path.Homotopic.Quotient.mk γ) e' = z' :=
    IsCoveringMap.monodromy_eq_of_path_in_sheet hp φp hφp γ hγφp e' z' heφp hzφp
  let fe' : q ⁻¹' {p e} := ⟨f e, hqfe⟩
  let gz' : q ⁻¹' {p z} := ⟨φq (p z), hgz⟩
  have hqmono : hq.monodromy (Path.Homotopic.Quotient.mk γ) fe' = gz' :=
    IsCoveringMap.monodromy_eq_of_path_in_sheet hq φq hφq γ hγφq fe' gz' hfeφq
      (φq.map_source hpzφq)
  have hα := α.naturality_apply (Path.Homotopic.Quotient.mk γ) e'
  have hαe : α.app (FundamentalGroupoid.mk (p e)) e' = fe' := by
    simpa only [e', fe', f] using IsCoveringMap.mapOfNatTrans_apply hp hq α e
  -- By definition, `monodromyFunctor.map γ` is `monodromy γ` on each fibre. Mathlib's simp lemma
  -- `monodromyFunctor_map` does not fire through the `TypeCat` coercion, so the two functor-map
  -- equations are obtained from the monodromy equations by definitional unfolding.
  have hpmap : hp.monodromyFunctor.map (Path.Homotopic.Quotient.mk γ) e' = z' := hpmono
  have hqmap : hq.monodromyFunctor.map (Path.Homotopic.Quotient.mk γ) fe' = gz' := hqmono
  rw [hpmap, hαe, hqmap] at hα
  exact congrArg Subtype.val hα

/-- The map forced by a natural transformation of monodromy functors is continuous when the
base is locally path-connected. -/
private theorem _root_.IsCoveringMap.continuous_mapOfNatTrans [LocallyPathConnectedSpace X]
    (hp : _root_.IsCoveringMap p) (hq : _root_.IsCoveringMap q)
    (α : hp.monodromyFunctor ⟶ hq.monodromyFunctor) :
    Continuous (IsCoveringMap.mapOfNatTrans hp hq α) := by
  rw [continuous_iff_continuousAt]
  intro e
  -- Choose compatible local sheets around `e` and its forced image.
  let f : E → F := IsCoveringMap.mapOfNatTrans hp hq α
  let φp := hp.isLocalHomeomorph.localInverseAt e
  let φq := hq.isLocalHomeomorph.localInverseAt (f e)
  let x : X := p e
  have heφp : e ∈ φp.target := by
    exact hp.isLocalHomeomorph.self_mem_localInverseAt_target
  have hfeφq : f e ∈ φq.target := by
    exact hq.isLocalHomeomorph.self_mem_localInverseAt_target
  have hφp : ⇑φp.symm = p := by
    exact hp.isLocalHomeomorph.localInverseAt_symm e
  have hφq : ⇑φq.symm = q := by
    exact hq.isLocalHomeomorph.localInverseAt_symm (f e)
  have hqfe : q (f e) = x := IsCoveringMap.proj_mapOfNatTrans hp hq α e
  have hxφp : x ∈ φp.source := by
    exact hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source
  have hxφq : x ∈ φq.source := hqfe ▸
    hq.isLocalHomeomorph.apply_self_mem_localInverseAt_source
  -- Refine their common base-side domain to a path-connected neighborhood of `x`.
  obtain ⟨U, ⟨hUopen, hxU, hUpath⟩, hUsub⟩ :=
    (isOpen_isPathConnected_basis x).mem_iff.mp
      ((φp.open_source.inter φq.open_source).mem_nhds ⟨hxφp, hxφq⟩)
  let V : Set E := φp.target ∩ p ⁻¹' U
  have hVopen : IsOpen V := φp.open_target.inter (hUopen.preimage hp.continuous)
  have heV : e ∈ V := ⟨heφp, hxU⟩
  let g : E → F := fun z ↦ φq (p z)
  have hg : ContinuousAt g e := by
    apply (φq.continuousAt hxφq).comp
    exact hp.continuous.continuousAt
  have hfg : IsCoveringMap.mapOfNatTrans hp hq α =ᶠ[𝓝 e] g := by
    filter_upwards [hVopen.mem_nhds heV] with z hz
    -- Transport from `e` to `z` inside both sheets and compare it by naturality of `α`.
    let joined : JoinedIn U x (p z) := hUpath.joinedIn x hxU (p z) hz.2
    exact IsCoveringMap.mapOfNatTrans_eq_of_path_in_sheets hp hq α φp φq hφp hφq
      joined.somePath (fun t ↦ (hUsub (joined.somePath_mem t)).1)
      (fun t ↦ (hUsub (joined.somePath_mem t)).2) heφp hz.1 hfeφq
  exact (continuousAt_congr hfg).mpr hg

/-- Over a locally path-connected base, every natural transformation between the monodromy
functors of two covering maps is induced by a continuous map over the base. -/
theorem _root_.IsCoveringMap.exists_map_of_monodromyNatTrans [LocallyPathConnectedSpace X]
    (hp : _root_.IsCoveringMap p) (hq : _root_.IsCoveringMap q)
    (α : hp.monodromyFunctor ⟶ hq.monodromyFunctor) :
    ∃ (f : C(E, F)) (hf : q ∘ f = p), IsCoveringMap.monodromyNatTrans hp hq f hf = α := by
  let f : C(E, F) := ⟨IsCoveringMap.mapOfNatTrans hp hq α, IsCoveringMap.continuous_mapOfNatTrans
      hp hq α⟩
  have hf : q ∘ f = p := by
    funext e
    exact IsCoveringMap.proj_mapOfNatTrans hp hq α e
  refine ⟨f, hf, ?_⟩
  ext ⟨x⟩ e
  obtain ⟨e, he⟩ := e
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at he
  subst x
  rw [IsCoveringMap.monodromyNatTrans_app]
  have he' : (⟨e, he⟩ : p ⁻¹' {p e}) = ⟨e, rfl⟩ := Subtype.ext rfl
  rw [he']
  have hfiber : Function.fiberMap f hf (p e) ⟨e, rfl⟩ =
      ⟨IsCoveringMap.mapOfNatTrans hp hq α e, IsCoveringMap.proj_mapOfNatTrans hp hq α e⟩ := by
    apply Subtype.ext
    exact Function.fiberMap_apply_coe f hf (p e) ⟨e, rfl⟩
  exact hfiber.trans (IsCoveringMap.mapOfNatTrans_apply hp hq α e).symm

end
