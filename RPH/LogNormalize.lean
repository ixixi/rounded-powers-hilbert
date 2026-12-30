module

public import RPH.LogCenter

@[expose] public section


/-! Lifting the inclusion of the Laurent ring to a local homomorphism
from a stalk of the normalization. -/
noncomputable section
open IsLocalRing RPH.DivisorOrder
namespace RPH.LogForm
variable {R C L : Type} [CommRing R] [CommRing C] [Field L]

theorem lift_ring (γ : C →+* L) (hi : Function.Injective γ) (f : R →+* L)
    (h : ∀ x, f x ∈ γ.range) : ∃ g : R →+* C, ∀ x, γ (g x) = f x := by
  choose g hg using fun x => (show ∃ y, γ y = f x from h x)
  exact ⟨{ toFun := g
           map_one' := hi (by rw [hg,map_one,map_one])
           map_zero' := hi (by rw [hg,map_zero,map_zero])
           map_mul' := fun _ _ => hi (by rw [hg,map_mul,map_mul,hg,hg])
           map_add' := fun _ _ => hi (by rw [hg,map_add,map_add,hg,hg]) },hg⟩

variable [IsLocalRing C]

theorem lift_to_stalk (φ : R →+* C) :
    let q := (maximalIdeal C).comap φ
    ∃ ψ : Localization.AtPrime q →+* C,
      IsLocalHom ψ ∧ ∀ x, ψ (algebraMap R (Localization.AtPrime q) x) = φ x := by
  let q := (maximalIdeal C).comap φ
  have h (y : q.primeCompl) : IsUnit (φ y) := notMem_maximalIdeal.mp y.property
  refine ⟨IsLocalization.lift h,⟨?_⟩,fun x => IsLocalization.lift_eq h x⟩
  intro x hx
  obtain ⟨r,s,rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl x
  rw [IsLocalization.lift_mk'] at hx
  rw [IsLocalization.AtPrime.isUnit_mk'_iff]
  exact notMem_maximalIdeal.mpr (isUnit_of_mul_isUnit_left hx)

variable [Algebra R L] [Algebra C L] [IsFractionRing C L]
    [IsIntegrallyClosed C]
local notation "D₀" => integralClosure R L

omit [IsLocalRing C] in
theorem lift_to_normalization (h : ∀ x, algebraMap R L x ∈ (algebraMap C L).range) :
    ∃ φ : D₀ →+* C, ∀ x, algebraMap C L (φ x) = algebraMap D₀ L x := by
  obtain ⟨g,hg⟩ := lift_ring _ (IsFractionRing.injective C L) _ h
  let _ := g.toAlgebra
  have : IsScalarTower R C L := .of_algebraMap_eq fun r => (hg r).symm
  refine lift_ring _ (IsFractionRing.injective C L) _ fun x => ?_
  exact IsIntegrallyClosed.algebraMap_eq_of_integral ((show IsIntegral R x.val from
    x.property).tower_top (A := C))

theorem normalization_at_pole [IsFractionRing (integralClosure R L) L]
    (h : ∀ x, algebraMap R L x ∈ (algebraMap C L).range)
    (η : L) (hη : η ∉ (algebraMap C L).range) (q : Ideal D₀)
    (hq : ∀ r : Ideal D₀, r.IsPrime → r.height = 1 → r ≠ q → LocalFraction r η) :
    ∃ p : Ideal D₀, ∃ _ : p.IsPrime, 1 ≤ p.height ∧ (p.height = 1 → p = q) ∧
    ∃ ψ : Localization.AtPrime p →+* C, IsLocalHom ψ ∧
      ∀ x, algebraMap C L (ψ (algebraMap R (Localization.AtPrime p) x)) = algebraMap R L x := by
  obtain ⟨φ,hφ⟩ := lift_to_normalization h
  let p := (maximalIdeal C).comap φ
  obtain ⟨h₁,h₂⟩ := pole_center φ _ hφ hη (p := p) (fun _ h => h) q hq
  obtain ⟨ψ,hψ,he⟩ := lift_to_stalk φ
  refine ⟨p,inferInstance,h₁,h₂,ψ,hψ,?_⟩
  intro x
  rw [IsScalarTower.algebraMap_apply R D₀ (Localization.AtPrime p),he,hφ,
    ← IsScalarTower.algebraMap_apply]

end RPH.LogForm
