module

public import RPH.RegularChange
public import RPH.RegularPower

@[expose] public section


/-! The geometric field of the first chart detects every relative
closedness test after the torus power maps. -/
noncomputable section
open scoped Classical TensorProduct
open Algebra.TensorProduct RPH.Coordinate RPH.Kummer Multiplicative
namespace RPH.GeometricField
variable {T L E : Type} [Field T] [Field L] [Field E] [Algebra T L]
    [Algebra T E] [Algebra L E] [IsScalarTower T L E] {s n : ℕ}

abbrev GeometricRing (T L : Type) [Field T] [Field L] [Algebra T L] :=
  L ⊗[T] AlgebraicClosure T

def fibreUnits (T : Type) [Field T] [Algebra T L] (t : Lattice s →* Lˣ) :
    Lattice s →* (GeometricRing T L)ˣ :=
  (Units.map (algebraMap L (GeometricRing T L)).toMonoidHom).comp t

theorem power_iff [CharZero E] [IsDomain (GeometricRing T L)] (t : Lattice s →* Lˣ)
    {x : Fin s → E} (hx : Represents (parameters t) n x) :
    RelClosed T E ↔ integral (fibreUnits T t) n := by
  let B := GeometricRing T L
  have h : Represents (parameters (fibreUnits T t)) n (fun i => (1 : B) ⊗ₜ[L] x i) :=
    baseChange B hx
  rw [any_chart _ h,← generic_iff (AlgebraicClosure T)]
  let e := cancelBaseChange T L L E (AlgebraicClosure T)
  exact (e.toMulEquiv.isDomain_iff).symm.trans (Algebra.TensorProduct.comm L E B).toMulEquiv.isDomain_iff

variable {S : Type} [Field S] [Algebra T S]

theorem finite_right [Algebra.EssFiniteType T L] :
    let _ : Algebra S (L ⊗[T] S) := rightAlgebra
    Algebra.EssFiniteType S (L ⊗[T] S) := by
  let _ : Algebra S (L ⊗[T] S) := rightAlgebra
  let e : (L ⊗[T] S) ≃ₐ[S] (S ⊗[T] L) :=
    AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.comm T L S).toRingEquiv) (fun _ => rfl)
  exact (Algebra.EssFiniteType.iff_of_algEquiv e).mpr inferInstance

theorem finite_specializations [CharZero T] [Algebra.EssFiniteType T L]
    [IsDomain (GeometricRing T L)] (t : Lattice s →* Lˣ) :
    let F := FractionRing (GeometricRing T L)
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧
      ((∀ n : ℕ, 0 < n → integral (fibreUnits T t) n) ↔
       ∀ p ∈ P, ∀ u : Fin s → Fin p, (∃ i, (u i).val ≠ 0) →
        ¬ ∃ y : Fˣ, Kummer.generic F (fibreUnits T t) (ofAdd (residue u)) = y^p) := by
  let S := AlgebraicClosure T
  let B := GeometricRing T L
  let _ : Algebra S B := rightAlgebra (R := T) (A := L) (B := S)
  have : Algebra.EssFiniteType S B := finite_right
  let F := FractionRing B
  have : CharZero F := charZero_of_injective_ringHom (algebraMap S F).injective
  exact finite_integral S F (fibreUnits T t)

def unitsMap (s : ℕ) : Lattice s →* (F s)ˣ where
  toFun u := ∏ i, Units.mk0 (coord i) (coord_ne i) ^ u.toAdd i
  map_one' := by simp
  map_mul' x y := by simp [zpow_add,Finset.prod_mul_distrib]

theorem unitsMap_apply (i : Fin s) : parameters (unitsMap s) i = coord i := by
  unfold parameters unitsMap
  simp only [MonoidHom.coe_mk,OneHom.coe_mk,toAdd_ofAdd]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

theorem power_represents (s : ℕ) (hn : 0 < n) :
    let _ : Algebra (F s) (F s) := (upward hn (s := s)).toRingHom.toAlgebra
    Represents (parameters (unitsMap s)) n (@coord s) := by
  let _ : Algebra (F s) (F s) := (upward hn (s := s)).toRingHom.toAlgebra
  constructor
  · intro i
    rw [unitsMap_apply]
    exact (upward_var hn i).symm
  intro B _ _ y hy
  simp only [unitsMap_apply] at hy
  obtain ⟨f,⟨hf,hx⟩,hu⟩ := extension hn (algebraMap (F s) B) y hy
  refine ⟨⟨f,fun c => DFunLike.congr_fun hf c⟩,hx,fun g hg =>
    AlgHom.toRingHom_injective (hu g.toRingHom ⟨?_,hg⟩)⟩
  exact RingHom.ext fun c => g.commutes c

end RPH.GeometricField
