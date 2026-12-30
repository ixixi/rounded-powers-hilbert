module

public import RPH.CoefficientFinite

@[expose] public section


/-! In any realization of the Laurent polynomial ring the coordinate
units and their inverses generate the algebra. -/
noncomputable section
open scoped Classical
open MvPolynomial RPH.FreeClosure
namespace RPH.Coefficient
variable {s N : ℕ} {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
  [Algebra (MvPolynomial (Fin s) k) R] [IsScalarTower k (MvPolynomial (Fin s) k) R]
  [IsLocalization.Away (∏ i : Fin s, (X i : MvPolynomial (Fin s) k)) R]

theorem generated (y : Fin s → Rˣ)
    (hy : ∀ i, (y i : R) = algebraMap (MvPolynomial (Fin s) k) R (X i)) :
    Generated k y := by
  intro T h a
  let D := ∏ i : Fin s, (X i : MvPolynomial (Fin s) k)
  let u (i) : T := ⟨_,(h i).1⟩
  let v (i) : T := ⟨_,(h i).2⟩
  have hu (i) : IsUnit (u i) :=
    ⟨Units.mkOfMulEqOne (u i) (v i) (Subtype.ext (Units.mul_inv (y i))),rfl⟩
  have hd : IsUnit (aeval u D) := by
    simp only [D,map_prod,aeval_X,IsUnit.prod_univ_iff]
    exact hu
  let g : R →ₐ[k] T := IsLocalization.Away.liftAlgHom D hd
  have hg : T.val.comp g = AlgHom.id k R := by
    apply IsLocalization.algHom_ext (Submonoid.powers D)
    apply algHom_ext
    intro i
    change T.val (g (algebraMap (MvPolynomial (Fin s) k) R (X i))) = _
    rw [show g = IsLocalization.Away.liftAlgHom D hd from rfl,
      IsLocalization.Away.liftAlgHom_apply,IsLocalization.Away.lift_eq]
    exact (congrArg T.val (aeval_X u i)).trans (hy i)
  have he : (g a : R) = a := DFunLike.congr_fun hg a
  exact he ▸ (g a).property

theorem torus_finite [Nontrivial R] (hn : 0 < N) (c : kˣ) :
    ∃ y : Fin s → Rˣ,
      (∀ i, (y i : R) = algebraMap (MvPolynomial (Fin s) k) R (X i)) ∧
      Module.Finite (freeRing k N y) R ∧ Module.Finite (productRing k N c y) R ∧
      Module.Finite (pairRing k N y) R := by
  let D := ∏ i : Fin s, (X i : MvPolynomial (Fin s) k)
  have h : IsUnit (algebraMap (MvPolynomial (Fin s) k) R D) :=
    IsLocalization.map_units R (⟨_,Submonoid.mem_powers _⟩ : Submonoid.powers D)
  unfold D at h
  rw [map_prod,IsUnit.prod_univ_iff] at h
  let y (i) := (h i).unit
  have hy : Generated k y := generated y (fun i => rfl)
  exact ⟨y,fun i => rfl,finite_free y hy hn,finite_product y hy hn c,finite_pair y hy hn⟩

end RPH.Coefficient
