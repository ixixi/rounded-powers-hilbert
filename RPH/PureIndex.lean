module

public import RPH.PrimePower
public import Mathlib.RingTheory.RamificationInertia.Ramification

@[expose] public section


/-! The order used in the pole estimates and the length definition of
the ramification index at the same height-one prime. -/
noncomputable section
open scoped nonZeroDivisors
open RPH.Laurent RPH.DivisorOrder IsLocalRing
namespace RPH.Series

section Center
variable {D Ω B : Type} [CommRing D] [Field Ω] [CommRing B] [Algebra D Ω]
  [Algebra D B] [Algebra B Ω] [IsScalarTower D B Ω]
  {q : Ideal D} [q.IsPrime] {v : AddValuation Ω (WithTop ℤ)}

/-- Passing from the integral closure to its stalk introduces only
denominators of order zero. -/
theorem center_localization (B : Type) [CommRing B] [Algebra D B] [Algebra B Ω]
    [IsScalarTower D B Ω] [IsLocalization.AtPrime B q] [IsLocalRing B]
    (hv : HasCenter q v) : HasCenter (maximalIdeal B) v := by
  have he (x : D) (y : q.primeCompl) :
      v (algebraMap B Ω (IsLocalization.mk' B x y)) = v (algebraMap D Ω x) := by
    have h := IsLocalization.mk'_spec B x y
    rw [← add_zero (v _), ← hv.2.1 y y.property, IsScalarTower.algebraMap_apply D B Ω,
      ← v.map_mul, ← map_mul, h, ← IsScalarTower.algebraMap_apply]
  refine ⟨?_,?_,?_⟩
  · intro b
    obtain ⟨x,y,rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl b
    rw [he]
    exact hv.1 x
  · intro b
    obtain ⟨x,y,rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl b
    rw [he,IsLocalization.AtPrime.mk'_mem_maximal_iff B q]
    exact hv.2.1 x
  · intro b
    obtain ⟨x,y,rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl b
    rw [he,IsLocalization.AtPrime.mk'_mem_maximal_iff B q]
    exact hv.2.2 x

variable [IsDomain B] [IsDiscreteValuationRing B] [IsFractionRing B Ω]

omit [Algebra D Ω] [Algebra D B] [IsScalarTower D B Ω] in
/-- The existence of an order −1 pole fixes the valuation normalization. -/
theorem uniformizer_value (hv : HasCenter (maximalIdeal B) v)
    {ξ : Ω} (hξ : v ξ = (↑(-1 : ℤ) : WithTop ℤ))
    {π : B} (hπ : Irreducible π) : v (algebraMap B Ω π) = 1 := by
  have hm : π ∈ maximalIdeal B := by rw [hπ.maximalIdeal_eq]; exact Ideal.subset_span rfl
  refine le_antisymm ?_ (hv.2.2 _ hm)
  rcases ValuationRing.isInteger_or_isInteger B ξ with ⟨x,hx⟩ | ⟨x,hx⟩
  · have h := hv.1 x
    rw [hx,hξ] at h
    have : (0 : ℤ) ≤ -1 := WithTop.coe_le_coe.mp h
    omega
  · have hx1 : v (algebraMap B Ω x) = 1 := by
      rw [hx,AddValuation.map_inv,hξ]
      norm_num
    have hxm : x ∈ maximalIdeal B := by
      by_contra hn
      have h := hv.2.1 x hn
      rw [hx1] at h
      norm_num at h
    rw [hπ.maximalIdeal_eq,Ideal.mem_span_singleton] at hxm
    obtain ⟨y,he⟩ := hxm
    rw [he,map_mul,v.map_mul] at hx1
    exact le_trans (le_add_of_nonneg_right (hv.1 y)) hx1.le

end Center

section Index
variable {R D Ω : Type} [CommRing R] [CommRing D] [IsDomain D] [IsNoetherianRing D]
  [IsIntegrallyClosed D] [Field Ω] [Algebra R D] [Algebra D Ω] [IsFractionRing D Ω]
  [Algebra R Ω] [IsScalarTower R D Ω] {q : Ideal D} [q.IsPrime]
  {v : AddValuation Ω (WithTop ℤ)} {ξ : Ω} {F : R}

set_option backward.isDefEq.respectTransparency.types false in
theorem order_eq_index (hq : q.height = 1) (hc : q.under R = Ideal.span {F})
    (hne : algebraMap R Ω F ≠ 0)
    (hv : HasCenter q v) (hξ : v ξ = (↑(-1 : ℤ) : WithTop ℤ)) :
    v (algebraMap R Ω F) = ((q.ramificationIdx R : ℤ) : WithTop ℤ) := by
  let B := Localization.AtPrime q
  let w : B →+* Ω := IsLocalization.map _ (T := D⁰) (RingHom.id D) q.primeCompl_le_nonZeroDivisors
  let _ := w.toAlgebra
  have : IsScalarTower D B Ω := IsScalarTower.of_algebraMap_eq'
    (by rw [RingHom.algebraMap_toAlgebra, IsLocalization.map_comp,RingHomCompTriple.comp_eq])
  have : IsScalarTower R B Ω := IsScalarTower.to₁₃₄ R D B Ω
  have := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization q.primeCompl B Ω
  have := dvr q hq B
  have hv' := center_localization B hv
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible B
  have hp := uniformizer_value hv' hξ hπ
  have hn : algebraMap R B F ≠ 0 := by
    intro h
    exact hne (by rw [IsScalarTower.algebraMap_apply R B Ω, h, map_zero])
  obtain ⟨n,u,hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hn hπ
  have hu0 := hv'.2.1 u (by simp [IsLocalRing.mem_maximalIdeal])
  have hspan : (q.under R).map (algebraMap R B) = maximalIdeal B ^ n := by
    rw [hc, Ideal.map_span, Set.image_singleton, hπ.maximalIdeal_eq, Ideal.span_singleton_pow]
    exact Ideal.span_singleton_eq_span_singleton.mpr ⟨u,hu⟩
  have he : q.ramificationIdx R = n := by
    rw [Ideal.ramificationIdx_def,hspan,IsDiscreteValuationRing.length_quotient_pow_maximalIdeal,
      ENat.toNat_natCast]
  have he' := congrArg (fun x => v (algebraMap B Ω x)) hu
  simp only [map_mul, v.map_mul, hu0, add_zero, map_pow, v.map_pow, hp] at he'
  rw [IsScalarTower.algebraMap_apply R B Ω, he', he]
  simp

end Index
end RPH.Series
