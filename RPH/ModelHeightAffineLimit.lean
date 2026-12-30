module

public import RPH.ModelHeightLimit
public import RPH.ModelHeightInterior
public import RPH.ModelHeightAt

@[expose] public section


/-! Affine expressions of bounded sequences on the generic fibre
and regular functions on the model at the centre. -/
noncomputable section
open Filter CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open scoped Classical
open RPH.ModelHeight.Fibre
namespace RPH.ModelHeight.Bounded
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {K R A : Type} [Field K] [CommRing R] [CommRing A]
    {X : Scheme.{0}} {v : AbsoluteValue K ℝ}

theorem Around.congr {x z : ℕ → (sp K ⟶ X)} {y : X}
    (h : Around v x y) (he : x =ᶠ[atInfinity] z) : Around v z y := by
  intro A _ j _ hj
  obtain ⟨f,hf,hb⟩ := h A j hj
  exact ⟨f,EventuallyEq.trans hf he,hb⟩

theorem factor_sequence (x : ℕ → (sp K ⟶ X)) (i : sp R ⟶ X) [IsOpenImmersion i]
    (hi : ∀ᶠ n in atInfinity, supp (x n) ∈ Set.range i) :
    ∃ f : ℕ → R →+* K, ∀ᶠ n in atInfinity, spMap (f n) ≫ i = x n := by
  obtain ⟨k,hk⟩ := hi.exists
  let t (n) := if supp (x n) ∈ Set.range i then n else k
  have ht (n) : Set.range (x (t n)) ⊆ Set.range i := by
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z (IsLocalRing.closedPoint K)]
    unfold t
    split <;> assumption
  choose f hf using fun n => lift_range i _ (ht n)
  refine ⟨f,?_⟩
  filter_upwards [hi] with n hn
  rw [hf,show t n = n from ite_eq_left hn]

theorem affine_test (U : X.Opens) (hU : IsAffineOpen U)
    (p : sp K ⟶ X) (hp : supp p ∈ U)
    (q : Γ(X,U) →+* K) (he : spMap q ≫ hU.fromSpec = p) (a : Γ(X,U)) :
    q a = scalar (evalAt p) U hp a := by
  subst p
  have hi : ∀ x, hU.fromSpec x ∈ U := by
    intro x
    exact (show Set.range hU.fromSpec ⊆ U from hU.range_fromSpec.le) (Set.mem_range_self x)
  have h : restrictToAffine hU.fromSpec hi a = a := by
    unfold restrictToAffine
    have hs : hU.fromSpec.appLE U ⊤ (fun x _ => hi x) ≫
        (Scheme.ΓSpecIso Γ(X,U)).hom = 𝟙 Γ(X,U) := by
      erw [Scheme.Hom.appLE,hU.fromSpec_app_self,Category.assoc,Category.assoc,← Functor.map_comp_assoc]
      have he : (eqToHom hU.fromSpec_preimage_self).op ≫
          (homOfLE hU.fromSpec_preimage_self.ge).op = 𝟙 _ := Subsingleton.elim _ _
      erw [he,CategoryTheory.Functor.map_id,Category.id_comp,Iso.inv_hom_id]
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hs) a
  exact (congrArg q h.symm).trans (restrictToAffine_eval hU.fromSpec hi q a).symm

theorem star_base (π : X ⟶ sp K) (x : ℕ → Pt π K) (f : ℕ → R →+* K) (i : sp R ⟶ X)
    (hi : ∀ᶠ n in atInfinity, spMap (f n) ≫ i = (x n).val) :
    (spMap (sequence f) ≫ i) ≫ π = spMap (const K) := by
  obtain ⟨p,hp⟩ := Spec.map_surjective (i ≫ π)
  rw [Category.assoc,← hp]
  change spMap (sequence f) ≫ spMap p.hom = _
  rw [sp_comp]
  apply congrArg spMap
  ext a
  apply Germ.coe_eq.mpr
  filter_upwards [hi] with n hn
  have h : (f n).comp p.hom = algebraMap K K := by
    apply sp_injective
    rw [← sp_comp]
    change spMap (f n) ≫ Spec.map p = _
    rw [hp,← Category.assoc,hn,(x n).property]
  exact DFunLike.congr_fun h a

end RPH.ModelHeight.Bounded
