module

public import RPH.ModelHeightAffineLimit

@[expose] public section


/-! The bounded coordinates on an affine open of the arithmetic model
determine a centre on the generic fibre over the same affine open. -/
noncomputable section
open Filter CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open scoped Classical
open RPH.ModelHeight.Fibre
namespace RPH.ModelHeight.Bounded
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {K R A : Type} [Field K] [CommRing R] [CommRing A]
    [NumberField K] {X : Scheme.{0}} {π : X ⟶ sp K}
    (v : AbsoluteValue K ℝ) (N : Arithmetic π)

theorem relative_lift (j : sp A ⟶ N.Y) (z : sp (Star K) ⟶ X)
    (hz : z ≫ π = spMap (const K)) (p : A →+* ring v)
    (hp : spMap ((ring v).subtype.comp p) ≫ j = z ≫ N.j) :
    ∃ t : sp (ring v) ⟶ X, spMap (ring v).subtype ≫ t = z ∧ t ≫ N.j = spMap p ≫ j := by
  let b := algebraMap (𝓞 K) K
  rw [← sp_comp,Category.assoc] at hp
  have hc : (spMap p ≫ j) ≫ N.base = spMap (constants v) ≫ spMap b := by
    obtain ⟨u,hu⟩ := Spec.map_surjective ((spMap p ≫ j) ≫ N.base)
    rw [← hu,sp_comp]
    change spMap u.hom = _
    apply congrArg spMap
    have he : (ring v).subtype.comp u.hom = (const K).comp b := by
      apply sp_injective
      rw [← sp_comp,← sp_comp]
      change spMap (ring v).subtype ≫ Spec.map u = _
      rw [hu,← Category.assoc,hp,Category.assoc,N.genericFibre.w,← Category.assoc,hz]
    ext a
    exact DFunLike.congr_fun he a
  have := (integers_generic K).2.1
  have : Mono N.j := N.genericFibre.mono_fst_of_mono
  refine ⟨N.genericFibre.lift _ _ hc,?_,N.genericFibre.lift_fst _ _ _⟩
  rw [← cancel_mono N.j,Category.assoc,N.genericFibre.lift_fst,hp]

theorem center_above (x : ℕ → Pt π K) (w : FinitePlace K)
    (u : ℕ → (sp (Ov w.maximalIdeal) ⟶ N.Y)) (hu : ∀ n, N.Extends (x n) w (u n))
    {U : N.Y.Opens} (hU : IsAffineOpen U) (h : ∀ᶠ n in atInfinity, supp (u n) ∈ U) :
    ∃ y : X, N.j y ∈ U ∧ Around w.val (fun n => (x n).val) y := by
  let j := hU.fromSpec
  have : IsAffineHom N.j := by
    exact MorphismProperty.of_isPullback (P := @IsAffineHom) N.genericFibre.flip inferInstance
  let W := N.j ⁻¹ᵁ U
  have hW := hU.preimage N.j
  let i := hW.fromSpec
  obtain ⟨a,ha⟩ := lift_range j (i ≫ N.j) (by
    rintro _ ⟨z,rfl⟩
    rw [show j = _ from rfl,hU.range_fromSpec]
    exact hW.range_fromSpec.le (Set.mem_range_self z))
  have hi : ∀ᶠ n in atInfinity, supp (x n).val ∈ Set.range i := by
    filter_upwards [h] with n hn
    exact hW.range_fromSpec.ge (extension_lift N.j (x n).val w (u n) (hu n) U hn).choose
  obtain ⟨f,hf⟩ := factor_sequence (fun n => (x n).val) i hi
  have hb (r : Γ(N.Y,U)) : Limited w.val ((sequence f).comp a r) := by
    refine (limited_coe w.val (fun n => f n (a r))).mpr ⟨1,?_⟩
    filter_upwards [h,hf] with n hn hfn
    obtain ⟨hp,ht⟩ := extension_lift N.j (x n).val w (u n) (hu n) U hn
    have he : spMap ((f n).comp a) ≫ j = (x n).val ≫ N.j := by
      rw [← sp_comp,Category.assoc,ha,← Category.assoc,hfn]
    have heq := affine_test U hU _ hp _ he r
    change w (((f n).comp a) r) ≤ 1
    rw [heq]
    change w (Scheme.stalkClosedPointTo ((x n).val ≫ N.j) _) ≤ 1
    rw [Scheme.stalkClosedPointTo_comp]
    exact ht r
  let p := ((sequence f).comp a).codRestrict (ring w.val) hb
  have hp : spMap ((ring w.val).subtype.comp p) ≫ j = (spMap (sequence f) ≫ i) ≫ N.j := by
    change spMap ((sequence f).comp a) ≫ _ = _
    rw [← sp_comp,Category.assoc,ha,Category.assoc]
  obtain ⟨t,ht,ht'⟩ := relative_lift w.val N j _ (star_base π x f i hf) p hp
  refine ⟨supp t,?_,(lift_center _ f i t ht).congr hf⟩
  change supp (t ≫ N.j) ∈ U
  rw [ht']
  exact hU.range_fromSpec.le (Set.mem_range_self _)

end RPH.ModelHeight.Bounded
