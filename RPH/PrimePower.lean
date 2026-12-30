module

public import RPH.DivisorOrder
public import Mathlib.RingTheory.IntegralClosure.GoingDown

@[expose] public section


/-! From a height-one prime on the normalization to all the denominator identities. -/
noncomputable section
open scoped Classical
open RPH.Laurent RPH.DivisorOrder RPH.Power Module
namespace RPH.PrimePower

theorem contraction {R D : Type} [CommRing R] [IsDomain R] [CommRing D] [IsDomain D]
    [UniqueFactorizationMonoid R] [IsNoetherianRing R] [IsNoetherianRing D]
    [Algebra R D] [FaithfulSMul R D] [Algebra.IsIntegral R D]
    (q : Ideal D) [q.IsPrime] (hq : q.height = 1) :
    ∃ F : R, Prime F ∧ q.under R = Ideal.span {F} := by
  let p := q.under R
  have hpn : p ≠ ⊥ := Ideal.under_ne_bot R (q.ne_bot_of_height_eq_one hq)
  have hp : p.height = 1 := by
    apply le_antisymm
    · have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p q
      rw [← hq,h]
      exact le_self_add
    · simpa [Order.one_le_iff_ne_zero]
  obtain ⟨F,hFp,hF⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot (inferInstance : p.IsPrime) hpn
  exact ⟨F,hF,p.eq_span_singleton_of_height_eq_one hp hFp hF⟩

theorem index {R D Ω : Type} [CommRing R] [IsDomain R] [CommRing D] [Field Ω]
    [Algebra R D] [Algebra D Ω] [Algebra R Ω] [IsScalarTower R D Ω]
    (hi : Function.Injective (algebraMap R Ω))
    {q : Ideal D} {F : R} (hF : Prime F) (hc : q.under R = Ideal.span {F})
    {v : AddValuation Ω (WithTop ℤ)} (hv : HasCenter q v) :
    (∀ r : R, 0 ≤ v (algebraMap R Ω r)) ∧
    (∀ g : R, ¬F ∣ g → v (algebraMap R Ω g) = 0) ∧
    ∃ e : ℕ, 0 < e ∧ v (algebraMap R Ω F) = ((e : ℤ) : WithTop ℤ) := by
  have hmem (x : R) : algebraMap R D x ∈ q ↔ F ∣ x := by
    change x ∈ q.under R ↔ _
    rw [hc,Ideal.mem_span_singleton]
  refine ⟨?_,?_,?_⟩
  · intro x
    rw [IsScalarTower.algebraMap_apply R D Ω]
    exact hv.1 _
  · intro x hx
    rw [IsScalarTower.algebraMap_apply R D Ω]
    exact hv.2.1 _ (mt (hmem x).mp hx)
  · have h1 : 1 ≤ v (algebraMap R Ω F) := by
      rw [IsScalarTower.algebraMap_apply R D Ω]
      exact hv.2.2 _ ((hmem F).mpr (dvd_refl F))
    have ht := v.ne_top_iff.mpr (show algebraMap R Ω F ≠ 0 from fun h => hF.ne_zero (hi (h.trans (map_zero _).symm)))
    obtain ⟨n,hn⟩ := WithTop.ne_top_iff_exists.mp ht
    rw [← hn] at h1
    have hn1 : 1 ≤ n := WithTop.coe_le_coe.mp h1
    exact ⟨n.toNat,by omega,by rw [Int.toNat_of_nonneg (by omega),hn]⟩

variable {E : Type} [Field E] [CharZero E] {s l : ℕ}
local notation "A₀" => RingOf E s l
local notation "L₀" => FractionRing (RingOf E s l)

set_option maxHeartbeats 800000 in
theorem all_powers (Ω : Type) [Field Ω] [Algebra A₀ Ω] [Algebra L₀ Ω]
    [IsScalarTower A₀ L₀ Ω] [FiniteDimensional L₀ Ω]
    (q : Ideal (integralClosure A₀ Ω)) [q.IsPrime] (hq : q.height = 1) :
    ∃ F : A₀, Prime F ∧ q.under A₀ = Ideal.span {F} ∧
      ∃ v : AddValuation Ω (WithTop ℤ), HasCenter q v ∧
      ∃ e : ℕ, 0 < e ∧ v (algebraMap A₀ Ω F) = ((e : ℤ) : WithTop ℤ) ∧
      ∃ (t : Finset Ω) (b : Basis t L₀ Ω), (∀ j, IsIntegral A₀ (b j)) ∧
      ∃ ξ : Ω, v ξ = (↑(-1 : ℤ) : WithTop ℤ) ∧
      (∀ p : Ideal (integralClosure A₀ Ω), p.IsPrime → p.height = 1 → p ≠ q → LocalFraction p ξ) ∧
      ∀ N : ℕ, 0 < N → ∃ g : A₀, ¬F ∣ g ∧ ∃ (ζ : Ω) (a : ℕ) (A : ↥t → A₀),
        ζ = algebraMap A₀ Ω g * ξ ^ N ∧ v ζ = (↑(-(N : ℤ)) : WithTop ℤ) ∧
        0 < a ∧ N ≤ a * e ∧ (∃ j, ¬F ∣ A j) ∧
        Denominator b F ζ a A ∧ ∀ m B, Denominator b F ζ m B → a ≤ m := by
  have := LaurentNormal.factorial E s l
  have := Power.noetherian E s l
  obtain ⟨hn,hi,hfrac⟩ := LaurentNormal.closure_normal (E := E) (s := s) (l := l) Ω
  have hinj : Function.Injective (algebraMap A₀ Ω) := by
    rw [IsScalarTower.algebraMap_eq A₀ L₀ Ω]
    exact (algebraMap L₀ Ω).injective.comp (IsFractionRing.injective A₀ L₀)
  have : FaithfulSMul A₀ (integralClosure A₀ Ω) := by
    apply (faithfulSMul_iff_algebraMap_injective _ _).mpr
    intro x y he
    apply hinj
    rw [IsScalarTower.algebraMap_apply A₀ (integralClosure A₀ Ω) Ω,IsScalarTower.algebraMap_apply A₀ (integralClosure A₀ Ω) Ω y,he]
  obtain ⟨F,hF,hc⟩ := contraction (R := A₀) q hq
  obtain ⟨v,hv,ξ,hξ,hother⟩ := single_pole q hq Ω
  obtain ⟨hR,hg,e,he,he'⟩ := index hinj hF hc hv
  obtain ⟨t,b,hb,h⟩ := Power.laurent Ω hF v hR hg he'
  exact ⟨F,hF,hc,v,hv,e,he,he',t,b,hb,ξ,hξ,hother,h ξ hξ⟩

end RPH.PrimePower
