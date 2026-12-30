module

import all RPHRelative.Tensor
public import RPHInputs.CInterface
public import RPHRelative.Pi
public import RPHRelative.Tensor

@[expose] public section


noncomputable section

open StableAdams.AlgebraicPermutativeCategories

namespace RPH.Splitting.Complex

variable {R X : Type} [CommRing R] [Algebra ℂ R] [TopologicalSpace X]
  (e : X ≃ₜ AffPt R)

/-- Identify the two scalar conventions by the tower equality, preserving evaluation. -/
private def pointEquiv (R B : Type) [CommRing R] [Algebra ℂ R] [CommRing B]
    [Algebra R B] [Algebra ℂ B] [IsScalarTower ℂ R B] : Points R B ≃ₜ AffPt B where
  toFun z := ⟨@AlgHom.toRingHom _ _ _ _ _ _ (Algebra.compHom B (algebraMap ℂ R)) _ z, fun c => by
      rw [IsScalarTower.algebraMap_apply ℂ R B]
      exact @AlgHom.commutes _ _ _ _ _ _ (Algebra.compHom B (algebraMap ℂ R)) _ z c⟩
  invFun z := @AlgHom.mk _ _ _ _ _ _ (Algebra.compHom B (algebraMap ℂ R)) _ z.toRingHom <| fun c => by
      change z (algebraMap R B (algebraMap ℂ R c)) = _
      rw [← IsScalarTower.algebraMap_apply ℂ R B]
      exact z.commutes c
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_rng.mpr continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_induced_dom

open HigherKilling in
/-- The factor sections enumerate the fibre, including the empty finite product. -/
theorem piSections (x : X) (ι : Type) [Fintype ι] :
    ∃ (s : ι → C(X, Points R (ι → R))) (hs : ∀ i y, proj e (ι → R) (s i y) = y),
      Function.Bijective (fun i => (⟨s i x, hs i x⟩ : (proj e (ι → R)) ⁻¹' {x})) := by
  classical
  let u := pointEquiv R (ι → R)
  let s : ι → C(X, Points R (ι → R)) := fun i =>
    ⟨u.symm ∘ piIncl (fun _ : ι => R) i ∘ e, u.symm.continuous.comp
      ((AffPt.continuous_comap (Pi.evalAlgHom ℂ (fun _ : ι => R) i)).comp e.continuous)⟩
  refine ⟨s, fun _ y => e.symm_apply_apply y, ?_, ?_⟩
  · intro i j h
    have he := congrArg (fun z : Points R (ι → R) => z (Pi.single i 1)) (congrArg Subtype.val h)
    change e x ((Pi.single i 1 : ι → R) i) = e x ((Pi.single i 1 : ι → R) j) at he
    by_contra hij
    simp [Ne.symm hij] at he
  · intro z
    obtain ⟨i,p,hp⟩ := exists_piIncl (fun _ : ι => R) (u z.val)
    have hpx : e.symm p = x := by
      change proj e (ι → R) (u.symm (piIncl (fun _ : ι => R) i p)) = x
      rw [hp]
      exact z.property
    refine ⟨i, Subtype.ext ?_⟩
    apply u.injective
    change piIncl (fun _ : ι => R) i (e x) = u z.val
    rwa [← e.symm_apply_eq.mp hpx]

/-- Use the underlying equivalence of Tau Ceti’s relative tensor product homeomorphism.
The right restriction is continuous for the evaluation topology. -/
private theorem relPairs {A : Type} [CommRing A] [Algebra ℂ A]
    (B : Type) [CommRing B] [Algebra R B] (a : R →ₐ[ℂ] A) :
    ∃ h : Points A (Pull B a.toRingHom) ≃ {p : AffPt A × Points R B //
        p.1.comp a = proj (Homeomorph.refl _) B p.2},
      Continuous (fun z => (h z).val.2) ∧
      ∀ z, (h z).val.1 = proj (Homeomorph.refl _) (Pull B a.toRingHom) z := by
  let _ : Algebra R A := a.toRingHom.toAlgebra
  let _ : IsScalarTower ℂ R A := IsScalarTower.of_algebraMap_eq fun c => (a.commutes c).symm
  let _ : Algebra ℂ B := Algebra.compHom B (algebraMap ℂ R)
  let _ : IsScalarTower ℂ R B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let h := TauCeti.relativeTensorProductEquiv ℂ R A B ℂ
  let u := pointEquiv A (TensorProduct R A B)
  refine ⟨u.toEquiv.trans h, ?_, fun _ => rfl⟩
  exact (AffPt.continuous_comap ((Algebra.TensorProduct.includeRight :
    B →ₐ[R] TensorProduct R A B).restrictScalars ℂ)).comp u.continuous

/-- Restrict the compatible-pair equivalence to the fibre at the given fixed point. -/
theorem pullFibres (x : X) (B : Type) [CommRing B] [Algebra R B]
    (a : R →ₐ[ℂ] R) (f : C(X,X)) (hf : f x = x)
    (ha : ∀ y, e (f y) = (e y).comp a) :
    ∃ (g : C(Points R (Pull B a.toRingHom), Points R B)),
      proj e B ∘ g = f ∘ proj e (Pull B a.toRingHom) ∧
      ∃ d : ((proj e (Pull B a.toRingHom)) ⁻¹' {x}) ≃ ((proj e B) ⁻¹' {x}),
        ∀ z : (proj e (Pull B a.toRingHom)) ⁻¹' {x}, g z = d z := by
  obtain ⟨h, hc, hl⟩ := relPairs B a
  let T := Pull B a.toRingHom
  let g : C(Points R T, Points R B) := ⟨fun z => (h z).val.2, hc⟩
  have h₁ (z : Points R T) : (h z).val.1 = e (proj e T z) := by
    rw [hl]
    exact (e.apply_symm_apply _).symm
  have h₂ (z : Points R B) : proj (Homeomorph.refl _) B z = e (proj e B z) :=
    (e.apply_symm_apply _).symm
  have hg (z : Points R T) : proj e B (g z) = f (proj e T z) := by
    apply e.injective
    rw [← h₂, ha, ← h₁]
    exact (h z).property.symm
  let d : ((proj e T) ⁻¹' {x}) → ((proj e B) ⁻¹' {x}) :=
    fun z => ⟨g z, (hg z).trans ((congrArg f (show proj e T z = x from z.property)).trans hf)⟩
  have hd : Function.Bijective d := by
    constructor
    · intro z w he
      apply Subtype.ext
      apply h.injective
      apply Subtype.ext
      refine Prod.ext ?_ (congrArg Subtype.val he)
      rw [h₁, h₁, show proj e T z = x from z.property, show proj e T w = x from w.property]
    · intro b
      have hb : (e x).comp a = proj (Homeomorph.refl _) B b := by
        rw [← ha, hf, h₂, show proj e B b = x from b.property]
      obtain ⟨z, hz⟩ := h.surjective ⟨(e x, b), hb⟩
      have hz₁ : proj e T z = x := e.injective <| (h₁ z).symm.trans
        (congrArg (fun v => v.val.1) hz)
      exact ⟨⟨z, hz₁⟩, Subtype.ext (congrArg (fun v => v.val.2) hz)⟩
  exact ⟨g, funext hg, Equiv.ofBijective d hd, fun _ => rfl⟩

end RPH.Splitting.Complex
