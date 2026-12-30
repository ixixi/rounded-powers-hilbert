module

public import RPH.ModelHeightGermMap

@[expose] public section


/-! The valuative criterion gives a point around which all regular
functions have bounded values along the ultrafilter. -/
noncomputable section
open Filter CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open scoped Classical
namespace RPH.ModelHeight.Bounded
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {K R A : Type} [Field K] [CommRing R] [CommRing A]
    {X : Scheme.{0}} (v : AbsoluteValue K ℝ)

def Around (x : ℕ → (sp K ⟶ X)) (y : X) : Prop :=
  ∀ (A : Type) [CommRing A] (j : sp A ⟶ X) [IsOpenImmersion j], y ∈ Set.range j →
    ∃ g : ℕ → A →+* K, (∀ᶠ n in atInfinity, spMap (g n) ≫ j = x n) ∧
      ∀ a : A, Limited v (sequence g a)

theorem star_lift (π : X ⟶ sp K) [IsProper π] (z : sp (Star K) ⟶ X)
    (hz : z ≫ π = spMap (const K)) :
    ∃ t : sp (ring v) ⟶ X, spMap (ring v).subtype ≫ t = z ∧ t ≫ π = spMap (constants v) := by
  have sq : CommSq z (spMap (ring v).subtype) π (spMap (constants v)) := by
    constructor
    rw [hz,sp_comp]
    rfl
  let S : ValuativeCommSq π := {
    R := ring v, K := Star K, i₁ := z
    i₂ := spMap (constants v), commSq := sq }
  have h : UniversallyClosed π := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at h
  have := h.1 S
  exact ⟨S.commSq.lift,S.commSq.fac_left,S.commSq.fac_right⟩

theorem lift_center (f : ℕ → R →+* K) (i : sp R ⟶ X) (t : sp (ring v) ⟶ X)
    (ht : spMap (ring v).subtype ≫ t = spMap (sequence f) ≫ i) :
    Around v (fun n => spMap (f n) ≫ i) (supp t) := by
  intro A _ j _ hj
  have hr : Set.range t ⊆ Set.range j := by
    rintro _ ⟨z,rfl⟩
    exact ((IsLocalRing.specializes_closedPoint z).map t.continuous).mem_open
      j.isOpenEmbedding.isOpen_range hj
  obtain ⟨p,hp⟩ := lift_range j t hr
  have hs : supp (spMap (sequence f) ≫ i) ∈ Set.range j := by
    rw [← ht]
    exact hr (Set.mem_range_self _)
  obtain ⟨g,hg,he⟩ := affine_sequence f i j hs
  refine ⟨g,hg,fun a => ?_⟩
  have h : sequence g = (ring v).subtype.comp p := by
    apply sp_injective
    rw [← sp_comp,← cancel_mono j,Category.assoc,hp,he,ht]
  rw [h]
  exact (p a).property

theorem center (π : X ⟶ sp K) [IsProper π] [Algebra K R] (i : sp R ⟶ X)
    (hi : i ≫ π = spMap (algebraMap K R)) (f : ℕ → R →ₐ[K] K) :
    ∃ y : X, Around v (fun n => spMap (f n).toRingHom ≫ i) y := by
  let g (n) := (f n).toRingHom
  have h : (spMap (sequence g) ≫ i) ≫ π = spMap (const K) := by
    rw [Category.assoc,hi,sp_comp]
    apply congrArg spMap
    ext a
    exact Germ.coe_eq.mpr (Eventually.of_forall fun n => (f n).commutes a)
  obtain ⟨t,ht,_⟩ := star_lift v π _ h
  exact ⟨_,lift_center v g i t ht⟩

end RPH.ModelHeight.Bounded
