/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors

Extracted from TauCetiProject/TauCeti at 0b489ca4d4c3b3b23a5ae00c01836f9b31f255ba,
RingTheory/TensorProduct/Maps.lean and RingTheory/TensorProduct/Compatible.lean.
Selected the ring lifts and the equivalence used for relative tensor products.
Imports adapted to the pinned mathlib, compatibility proof supplied explicitly in tensorProductLift_tmul.
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps

public section

open TensorProduct

namespace Algebra.TensorProduct

section LiftRingHomOfCommute

variable {R A B T : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B]
  [Algebra R B] [Semiring T]

/-- The ring homomorphism `A ⊗[R] B →+* T`, `a ⊗ b ↦ x a * y b`, induced by ring homomorphisms
`x : A →+* T` and `y : B →+* T` which agree on `R` and have commuting images. This is the
ring-homomorphism form of `Algebra.TensorProduct.lift`: no `R`-algebra structure on `T` is
involved, and `T` need not be commutative. -/
noncomputable def liftRingHomOfCommute (x : A →+* T) (y : B →+* T)
    (h : x.comp (algebraMap R A) = y.comp (algebraMap R B))
    (hxy : ∀ a b, Commute (x a) (y b)) : A ⊗[R] B →+* T :=
  let C := Subsemiring.centralizer (Set.range (x.comp (algebraMap R A)))
  let x' : A →+* C := x.codRestrict C fun a ↦ by
    rintro _ ⟨r, rfl⟩
    exact ((Algebra.commute_algebraMap_left r a).map x).eq
  let y' : B →+* C := y.codRestrict C fun b ↦ by
    rintro _ ⟨r, rfl⟩
    have hr : x (algebraMap R A r) = y (algebraMap R B r) := congr($h r)
    rw [RingHom.comp_apply, hr]
    exact ((Algebra.commute_algebraMap_left r b).map y).eq
  letI : Algebra R C := (x'.comp (algebraMap R A)).toAlgebra' fun r c ↦
    Subtype.ext (c.property _ ⟨r, rfl⟩)
  C.subtype.comp (lift (S := R) { x' with commutes' := fun _ ↦ rfl }
    { y' with commutes' := fun r ↦ Subtype.ext (congr($h r).symm) }
    fun a b ↦ Subtype.ext (hxy a b).eq).toRingHom

variable (x : A →+* T) (y : B →+* T) (h : x.comp (algebraMap R A) = y.comp (algebraMap R B))
  (hxy : ∀ a b, Commute (x a) (y b))

@[simp]
theorem liftRingHomOfCommute_tmul (a : A) (b : B) :
    liftRingHomOfCommute x y h hxy (a ⊗ₜ b) = x a * y b := by
  -- `lift_tmul` gives `x' a * y' b` in the centralizer, whose subtype coercion is `x a * y b`.
  unfold liftRingHomOfCommute
  rfl

end LiftRingHomOfCommute

section LiftRingHom

variable {R A B T : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B]
  [Algebra R B] [CommSemiring T]

/-- The ring homomorphism `A ⊗[R] B →+* T`, `a ⊗ b ↦ x a * y b`, induced by ring homomorphisms
`x : A →+* T` and `y : B →+* T` into a commutative semiring which agree on `R`: the case of
`liftRingHomOfCommute` where the images commute automatically. The sources `A` and `B` need not
be commutative, and no `R`-algebra structure on `T` is involved. -/
noncomputable def liftRingHom (x : A →+* T) (y : B →+* T)
    (h : x.comp (algebraMap R A) = y.comp (algebraMap R B)) : A ⊗[R] B →+* T :=
  liftRingHomOfCommute x y h fun _ _ ↦ .all _ _

variable (x : A →+* T) (y : B →+* T) (h : x.comp (algebraMap R A) = y.comp (algebraMap R B))

@[simp]
theorem liftRingHom_tmul (a : A) (b : B) : liftRingHom x y h (a ⊗ₜ b) = x a * y b := by
  simp [liftRingHom]

end LiftRingHom

end Algebra.TensorProduct

open Algebra.TensorProduct

namespace AlgHom

variable {k C A B R : Type*} [CommSemiring k] [CommSemiring C] [Algebra k C]
  [Semiring A] [Algebra C A] [Algebra k A] [IsScalarTower k C A]
  [Semiring B] [Algebra C B] [Algebra k B] [IsScalarTower k C B]

section Lift

variable [CommSemiring R] [Algebra k R]

/-- Extend two `k`-algebra maps agreeing on `C` to `A ⊗[C] B`. No `C`-algebra structure
on the target is prescribed. -/
noncomputable def tensorProductLift (x : A →ₐ[k] R) (y : B →ₐ[k] R)
    (h : x.comp (IsScalarTower.toAlgHom k C A) =
      y.comp (IsScalarTower.toAlgHom k C B)) : A ⊗[C] B →ₐ[k] R :=
  { liftRingHom x.toRingHom y.toRingHom (congrArg AlgHom.toRingHom h) with
    commutes' := fun r ↦ by
      simp [algebraMap_def, liftRingHom_tmul] }

/-- The compatible lift multiplies the values on pure tensors. -/
@[simp]
theorem tensorProductLift_tmul (x : A →ₐ[k] R) (y : B →ₐ[k] R)
    (h : x.comp (IsScalarTower.toAlgHom k C A) =
      y.comp (IsScalarTower.toAlgHom k C B)) (a : A) (b : B) :
    tensorProductLift x y h (a ⊗ₜ[C] b) = x a * y b :=
  liftRingHom_tmul _ _ (congrArg AlgHom.toRingHom h) _ _

/-- Restricting a compatible lift to the left factor recovers the first map. -/
@[simp]
theorem tensorProductLift_comp_includeLeft (x : A →ₐ[k] R) (y : B →ₐ[k] R)
    (h : x.comp (IsScalarTower.toAlgHom k C A) =
      y.comp (IsScalarTower.toAlgHom k C B)) :
    (tensorProductLift x y h).comp includeLeft = x := by
  ext a
  simp

/-- Restricting a compatible lift to the right factor recovers the second map. -/
@[simp]
theorem tensorProductLift_comp_includeRight (x : A →ₐ[k] R) (y : B →ₐ[k] R)
    (h : x.comp (IsScalarTower.toAlgHom k C A) =
      y.comp (IsScalarTower.toAlgHom k C B)) :
    (tensorProductLift x y h).comp (includeRight.restrictScalars k) = y := by
  ext b
  simp

end Lift

section Restriction

variable [Semiring R] [Algebra k R]

/-- The restrictions of a point of a relative tensor product agree on the middle algebra. -/
theorem comp_includeLeft_eq_comp_includeRight (x : A ⊗[C] B →ₐ[k] R) :
    (x.comp Algebra.TensorProduct.includeLeft).comp (IsScalarTower.toAlgHom k C A) =
      (x.comp (Algebra.TensorProduct.includeRight.restrictScalars k)).comp
        (IsScalarTower.toAlgHom k C B) := by
  ext c
  simp [Algebra.TensorProduct.tmul_one_eq_one_tmul]

end Restriction

variable [CommSemiring R] [Algebra k R]

/-- An algebra map out of a relative tensor product is the compatible lift of its restrictions. -/
@[simp]
theorem tensorProductLift_restrict (x : A ⊗[C] B →ₐ[k] R) :
    (x.comp includeLeft).tensorProductLift (x.comp (includeRight.restrictScalars k))
      x.comp_includeLeft_eq_comp_includeRight = x := by
  apply AlgHom.toRingHom_injective
  apply Algebra.TensorProduct.ringHom_ext <;> ext <;> simp [← Algebra.TensorProduct.one_def]

end AlgHom

namespace TauCeti

variable {k C A B R : Type*} [CommSemiring k] [CommSemiring C] [Algebra k C]
  [Semiring A] [Algebra C A] [Algebra k A] [IsScalarTower k C A]
  [Semiring B] [Algebra C B] [Algebra k B] [IsScalarTower k C B]
  [CommSemiring R] [Algebra k R]

variable (k C A B R) in
/-- Algebra maps out of a relative tensor product correspond to compatible pairs of algebra maps,
without prescribing the common map from the middle algebra to the target. -/
noncomputable def relativeTensorProductEquiv :
    (A ⊗[C] B →ₐ[k] R) ≃
      {p : (A →ₐ[k] R) × (B →ₐ[k] R) //
        p.1.comp (IsScalarTower.toAlgHom k C A) =
          p.2.comp (IsScalarTower.toAlgHom k C B)} where
  toFun x := ⟨⟨x.comp Algebra.TensorProduct.includeLeft,
    x.comp (Algebra.TensorProduct.includeRight.restrictScalars k)⟩,
    x.comp_includeLeft_eq_comp_includeRight⟩
  invFun p := p.val.1.tensorProductLift p.val.2 p.property
  left_inv := AlgHom.tensorProductLift_restrict
  right_inv p := by ext <;> simp

end TauCeti
