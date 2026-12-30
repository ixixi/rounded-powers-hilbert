module

public import RPH.Laurent
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
public import Mathlib.RingTheory.Noetherian.UniqueFactorizationDomain
public import Mathlib.RingTheory.Valuation.Basic

@[expose] public section


/-! A single denominator at a prime in a Laurent polynomial ring. -/
noncomputable section
open scoped Classical nonZeroDivisors
open Module Polynomial RPH.Laurent
namespace RPH.Power

theorem finite_type (E : Type) [Field E] (s l : ℕ) :
    Algebra.FiniteType E (RingOf E s l) := by
  have : AddMonoid.FG (Exponent s l) :=
    inferInstanceAs (AddMonoid.FG ((Fin s → ℤ) × (Fin l → ℕ)))
  exact AddMonoidAlgebra.finiteType_of_fg E _

theorem noetherian (E : Type) [Field E] (s l : ℕ) :
    IsNoetherianRing (RingOf E s l) := by
  have := finite_type E s l
  exact Algebra.FiniteType.isNoetherianRing E _

variable {R L Ω J : Type} [CommRing R] [IsDomain R] [Field L] [Field Ω]
  [Algebra R L] [IsFractionRing R L] [Algebra L Ω] [Algebra R Ω] [IsScalarTower R L Ω]
  [Fintype J]

theorem integral_basis (R L Ω : Type) [CommRing R] [IsDomain R] [Field L] [Field Ω]
    [Algebra R L] [IsFractionRing R L] [Algebra L Ω] [Algebra R Ω] [IsScalarTower R L Ω]
    [FiniteDimensional L Ω] :
    ∃ (s : Finset Ω) (b : Basis s L Ω), ∀ j, IsIntegral R (b j) :=
  FiniteDimensional.exists_is_basis_integral R L Ω

omit [IsDomain R] in
theorem nonneg_integral (v : AddValuation Ω (WithTop ℤ))
    (hv : ∀ r : R, 0 ≤ v (algebraMap R Ω r)) {x : Ω} (hx : IsIntegral R x) :
    0 ≤ v x := by
  let w := v.toValuation
  have h (r : R) : w (algebraMap R Ω r) ≤ 1 := hv r
  change w x ≤ 1
  obtain ⟨f,hm,hf⟩ := hx
  have hn : f.natDegree ≠ 0 := by
    intro hn
    rw [Polynomial.natDegree_eq_zero] at hn
    obtain ⟨c,rfl⟩ := hn
    have hc : c = 1 := by simpa [Monic] using hm
    simp [hc] at hf
  simp only [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree,
    map_one, one_mul, add_eq_zero_iff_eq_neg] at hf
  apply_fun w at hf
  simp only [Valuation.map_neg, Valuation.map_pow] at hf
  contrapose! hf
  refine ne_of_lt (w.map_sum_lt ?_ ?_)
  · simp [hn, (hf.trans' zero_lt_one).ne']
  · simp only [Finset.mem_range, Valuation.map_mul, Valuation.map_pow]
    intro _ hi
    exact mul_lt_of_le_one_of_lt (h _) (pow_lt_pow_right₀ hf hi)

theorem clear (R : Type) [CommRing R] [IsDomain R] [Algebra R L] [IsFractionRing R L]
    (b : Basis J L Ω) (z : Ω) :
    ∃ d : R, d ≠ 0 ∧ ∃ A : J → R, (algebraMap R L d) • z =
      ∑ j, (algebraMap R L (A j)) • b j := by
  obtain ⟨d,h⟩ := IsLocalization.exist_integer_multiples_of_finite R⁰ (fun j => b.repr z j)
  have hx (j : J) : ∃ a : R, algebraMap R L a = algebraMap R L d.val * b.repr z j := by
    obtain ⟨a,ha⟩ := h j
    exact ⟨a,ha.trans (Algebra.smul_def d.val _)⟩
  choose A hA using hx
  refine ⟨d,nonZeroDivisors.ne_zero d.property,A,?_⟩
  simp only [hA, mul_smul, ← Finset.smul_sum, b.sum_repr]

omit [IsDomain R] [IsFractionRing R L] in
theorem lower_bound (v : AddValuation Ω (WithTop ℤ))
    (hR : ∀ r : R, 0 ≤ v (algebraMap R Ω r)) {F : R} {e N a : ℕ}
    (he : v (algebraMap R Ω F) = ((e : ℤ) : WithTop ℤ))
    (b : Basis J L Ω) (hb : ∀ j, IsIntegral R (b j)) {ζ : Ω}
    (hz : v ζ = (↑(-(N : ℤ)) : WithTop ℤ)) {A : J → R}
    (hA : algebraMap R L (F ^ a) • ζ = ∑ j, algebraMap R L (A j) • b j) :
    N ≤ a * e := by
  have h : 0 ≤ v (algebraMap R L (F ^ a) • ζ) := by
    rw [hA]
    apply v.map_le_sum
    intro j _
    rw [IsScalarTower.algebraMap_smul, Algebra.smul_def, v.map_mul]
    exact add_nonneg (hR _) (nonneg_integral v hR (hb _))
  rw [IsScalarTower.algebraMap_smul, Algebra.smul_def, v.map_mul, map_pow,
      v.map_pow, he, hz, ← WithTop.coe_nsmul, ← WithTop.coe_add (a • (e : ℤ)) (-(N : ℤ))] at h
  have hn : (0 : ℤ) ≤ a • (e : ℤ) + -(N : ℤ) := WithTop.coe_le_coe.mp h
  rw [nsmul_eq_mul, ← sub_eq_add_neg, sub_nonneg] at hn
  exact_mod_cast hn

omit [IsDomain R] [Algebra R Ω] [IsScalarTower R L Ω] in
theorem minimal (b : Basis J L Ω) {F : R} (hF : Prime F) (ζ : Ω)
    (h : ∃ a : ℕ, ∃ A : J → R, algebraMap R L (F ^ a) • ζ =
      ∑ j, algebraMap R L (A j) • b j) :
    ∃ a : ℕ, ∃ A : J → R, algebraMap R L (F ^ a) • ζ =
      ∑ j, algebraMap R L (A j) • b j ∧
      (∀ m : ℕ, (∃ B : J → R, algebraMap R L (F ^ m) • ζ =
        ∑ j, algebraMap R L (B j) • b j) → a ≤ m) ∧
      (0 < a → ∃ j, ¬F ∣ A j) := by
  obtain ⟨A,hA⟩ := Nat.find_spec h
  refine ⟨Nat.find h,A,hA,fun _ he => Nat.find_min' h he,?_⟩
  intro hp
  by_contra! hall
  choose B hB using hall
  apply Nat.find_min h (m := Nat.find h - 1) (Nat.sub_lt hp (by decide))
  refine ⟨B,?_⟩
  have hF' : algebraMap R L F ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R L)).mpr hF.ne_zero
  have e : F ^ Nat.find h = F * F ^ (Nat.find h - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hp]
  rw [e,map_mul,mul_smul] at hA
  simp only [hB,map_mul,mul_smul,← Finset.smul_sum] at hA
  exact smul_right_injective _ hF' hA

def Denominator (b : Basis J L Ω) (F : R) (ζ : Ω) (a : ℕ) (A : J → R) : Prop :=
  algebraMap R L (F ^ a) • ζ = ∑ j, algebraMap R L (A j) • b j

theorem single [IsNoetherianRing R] (b : Basis J L Ω) (hb : ∀ j, IsIntegral R (b j))
    {F : R} (hF : Prime F) (v : AddValuation Ω (WithTop ℤ))
    (hR : ∀ r : R, 0 ≤ v (algebraMap R Ω r))
    (hc : ∀ g : R, ¬F ∣ g → v (algebraMap R Ω g) = 0)
    {e : ℕ} (he : v (algebraMap R Ω F) = ((e : ℤ) : WithTop ℤ))
    {ξ : Ω} (hξ : v ξ = (↑(-1 : ℤ) : WithTop ℤ)) {N : ℕ} (hN : 0 < N) :
    ∃ g : R, ¬F ∣ g ∧ ∃ (ζ : Ω) (a : ℕ) (A : J → R),
      ζ = algebraMap R Ω g * ξ ^ N ∧ v ζ = (↑(-(N : ℤ)) : WithTop ℤ) ∧
      0 < a ∧ N ≤ a * e ∧ (∃ j, ¬F ∣ A j) ∧
      Denominator b F ζ a A ∧ ∀ m B, Denominator b F ζ m B → a ≤ m := by
  obtain ⟨d,hd,A,hA⟩ := clear R b (ξ ^ N)
  obtain ⟨g,hdg,hg⟩ := (FiniteMultiplicity.of_not_isUnit hF.not_isUnit hd).exists_eq_pow_mul_and_not_dvd
  let ζ := algebraMap R Ω g * ξ ^ N
  have hz : v ζ = (↑(-(N : ℤ)) : WithTop ℤ) := by
    unfold ζ
    rw [v.map_mul, hc g hg, zero_add, v.map_pow, hξ, ← WithTop.coe_nsmul]
    simp
  have ha : algebraMap R L (F ^ multiplicity F d) • ζ =
        ∑ j, algebraMap R L (A j) • b j := by
    rw [hdg,map_mul,mul_smul,IsScalarTower.algebraMap_smul L g,Algebra.smul_def g] at hA
    exact hA
  obtain ⟨a,B,hB,hm,hnd⟩ := minimal b hF ζ ⟨_,A,ha⟩
  have lo := lower_bound v hR he b hb hz hB
  have hp : 0 < a := Nat.pos_of_ne_zero (fun e => by simp [e,hN.ne'] at lo)
  exact ⟨g,hg,ζ,a,B,rfl,hz,hp,lo,hnd hp,hB,fun m C hC => hm m ⟨C,hC⟩⟩

section LaurentPower
variable {E : Type} [Field E] {s l : ℕ}
local notation "A₀" => RingOf E s l
local notation "L₀" => FractionRing (RingOf E s l)

theorem laurent (Ω : Type) [Field Ω] [Algebra A₀ Ω] [Algebra L₀ Ω]
    [IsScalarTower A₀ L₀ Ω] [FiniteDimensional L₀ Ω]
    {F : A₀} (hF : Prime F) (v : AddValuation Ω (WithTop ℤ))
    (hR : ∀ r : A₀, 0 ≤ v (algebraMap A₀ Ω r))
    (hc : ∀ g : A₀, ¬F ∣ g → v (algebraMap A₀ Ω g) = 0)
    {e : ℕ} (he : v (algebraMap A₀ Ω F) = ((e : ℤ) : WithTop ℤ)) :
    ∃ (t : Finset Ω) (b : Basis t L₀ Ω), (∀ j, IsIntegral A₀ (b j)) ∧
      ∀ ξ : Ω, v ξ = (↑(-1 : ℤ) : WithTop ℤ) → ∀ N : ℕ, 0 < N →
        ∃ g : A₀, ¬F ∣ g ∧ ∃ (ζ : Ω) (a : ℕ) (A : ↥t → A₀),
          ζ = algebraMap A₀ Ω g * ξ ^ N ∧ v ζ = (↑(-(N : ℤ)) : WithTop ℤ) ∧
          0 < a ∧ N ≤ a * e ∧ (∃ j, ¬F ∣ A j) ∧
          Denominator b F ζ a A ∧ ∀ m B, Denominator b F ζ m B → a ≤ m := by
  have := noetherian E s l
  obtain ⟨t,b,hb⟩ := integral_basis A₀ L₀ Ω
  exact ⟨t,b,hb,fun _ hξ _ hN => single b hb hF v hR hc he hξ hN⟩

end LaurentPower
end RPH.Power
