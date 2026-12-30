module

public import RPH.PureParameter

@[expose] public section


/-! The codimension and the ramification condition transported along
a local homomorphism from the normalization stalk. -/
noncomputable section
open IsLocalRing
namespace RPH.LogForm
variable {D C : Type} [CommRing D] [CommRing C] [IsLocalRing C]
    [IsDomain D] [IsNoetherianRing D] [IsIntegrallyClosed D]
    (R : Type) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [IsNoetherianRing R] [Algebra R D] [FaithfulSMul R D] [Module.Finite R D]
    (p : Ideal D) [p.IsPrime]
local notation "A₀" => Localization.AtPrime (p.under R)
local notation "B₀" => Localization.AtPrime p

theorem ramified_image (h : 1 ≤ p.height) (he : p.height = 1 → 1 < p.ramificationIdx R)
    (ψ : B₀ →+* C) [IsLocalHom ψ] :
    let _ := Localization.AtPrime.algebraOfLiesOver (p.under R) p
    1 ≤ ringKrullDim A₀ ∧ (ringKrullDim A₀ = 1 → ∀ u : A₀, maximalIdeal A₀ = Ideal.span {u} →
      ∃ π ∈ maximalIdeal C, ∃ (w : C) (e : ℕ), 1 < e ∧ ψ (algebraMap A₀ B₀ u) = w * π ^ e) := by
  let _ := Localization.AtPrime.algebraOfLiesOver (p.under R) p
  have hd := Series.local_dimensions R p
  rw [← hd,IsLocalization.AtPrime.ringKrullDim_eq_height p]
  refine ⟨by simpa using h,?_⟩
  intro h1 u hu
  have hp : p.height = 1 := by simpa using h1
  obtain ⟨F,hF,hc⟩ := PrimePower.contraction (R := R) p hp
  obtain ⟨π,hπ,hs⟩ := Series.local_parameter_power p hp hF.ne_zero hc
  obtain ⟨w,hw⟩ := hs u hu
  refine ⟨ψ π,map_nonunit ψ π ?_,ψ w,p.ramificationIdx R,he hp,?_⟩
  · exact hπ.not_isUnit
  rw [hw,map_mul,map_pow]

end RPH.LogForm
