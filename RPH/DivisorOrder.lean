module

public import RPH.LaurentNormal
public import Mathlib.RingTheory.Ideal.UFD
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.KrullDimension.LocalRing
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

@[expose] public section


/-! A height-one prime on a normal Noetherian domain yields an order function. -/
noncomputable section
open scoped Classical WithZero nonZeroDivisors
open IsDedekindDomain IsLocalRing
namespace RPH.DivisorOrder

variable {D K : Type} [CommRing D] [IsDomain D] [Field K]

def ord (x : ℤᵐ⁰) : WithTop ℤ := if x = 0 then ⊤ else ↑(-WithZero.log x)

theorem ord_exp (n : ℤ) : ord (WithZero.exp n) = ↑(-n) := by
  simp [ord]

theorem ord_le {x y : ℤᵐ⁰} : ord y ≤ ord x ↔ x ≤ y := by
  by_cases hx : x = 0
  · simp [hx,ord]
  by_cases hy : y = 0
  · simp [hy,ord,hx]
  simp only [ord,ite_eq_right hx,ite_eq_right hy,WithTop.coe_le_coe,neg_le_neg_iff,WithZero.log_le_log hx hy]

theorem ord_mul (x y : ℤᵐ⁰) : ord (x*y) = ord x + ord y := by
  by_cases hx : x = 0
  · simp [hx,ord]
  by_cases hy : y = 0
  · simp [hy,ord]
  simp only [ord,ite_eq_right hx,ite_eq_right hy,ite_eq_right (mul_ne_zero hx hy),WithZero.log_mul hx hy,neg_add,WithTop.coe_add]

def additive (w : Valuation K ℤᵐ⁰) : AddValuation K (WithTop ℤ) :=
  AddValuation.of (fun x => ord (w x))
    (by simp [ord]) (by simp [ord]) (fun x y => by
      rw [min_le_iff,ord_le,ord_le,← le_max_iff]
      exact w.map_add _ _)
    (fun x y => by rw [w.map_mul,ord_mul])

theorem dvr [IsNoetherianRing D] [IsIntegrallyClosed D]
    (q : Ideal D) [q.IsPrime] (hq : q.height = 1)
    (B : Type) [CommRing B] [IsDomain B] [Algebra D B] [IsLocalization.AtPrime B q] :
    IsDiscreteValuationRing B := by
  have := IsLocalization.AtPrime.isLocalRing B q
  have := IsLocalization.isNoetherianRing q.primeCompl B inferInstance
  have hi : IsIntegrallyClosed B :=
    isIntegrallyClosed_of_isLocalization B q.primeCompl q.primeCompl_le_nonZeroDivisors
  have hd : ringKrullDim B = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height q B,hq]
    simp
  have hnf := (ringKrullDim_eq_one_iff_of_isLocalRing_isDomain.mp hd).1
  apply ((IsDiscreteValuationRing.TFAE B hnf).out 1 4).mpr
  refine ⟨hi,maximalIdeal B,
    ⟨mt isField_iff_maximalIdeal_eq.mpr hnf,inferInstance⟩,?_⟩
  intro p hp
  exact IsLocalRing.eq_maximalIdeal
    (Ring.krullDimLE_one_iff_of_noZeroDivisors.mp (Ring.krullDimLE_iff.mpr
      (by simp [hd])) p hp.1 hp.2)

theorem ord_one : ord 1 = 0 := by simp [ord]

theorem ord_ge_one {x : ℤᵐ⁰} (hx : x < 1) : 1 ≤ ord x := by
  by_cases h : x = 0
  · simp [h,ord]
  have : WithZero.log x < 0 := by
    rw [← WithZero.exp_lt_exp,WithZero.exp_log h,WithZero.exp_zero]
    exact hx
  change (↑(1 : ℤ) : WithTop ℤ) ≤ ord x
  rw [ord,ite_eq_right h,WithTop.coe_le_coe]
  omega

variable [Algebra D K]

def HasCenter (q : Ideal D) (v : AddValuation K (WithTop ℤ)) : Prop :=
  (∀ x : D, 0 ≤ v (algebraMap D K x)) ∧
  (∀ x : D, x ∉ q → v (algebraMap D K x) = 0) ∧
  (∀ x : D, x ∈ q → 1 ≤ v (algebraMap D K x))

variable [IsFractionRing D K]

def LocalFraction (q : Ideal D) (x : K) : Prop :=
  ∃ r : D, r ∉ q ∧ ∃ a : D, algebraMap D K r * x = algebraMap D K a

set_option backward.isDefEq.respectTransparency.types false in
theorem local_order [IsNoetherianRing D] [IsIntegrallyClosed D]
    (q : Ideal D) [q.IsPrime] (hq : q.height = 1)
    (K : Type) [Field K] [Algebra D K] [IsFractionRing D K] :
    ∃ v : AddValuation K (WithTop ℤ), HasCenter q v ∧
      (∀ x : K, 0 ≤ v x → LocalFraction q x) ∧
      ∃ y : K, v y = (↑(-1 : ℤ) : WithTop ℤ) := by
  let B := Localization.AtPrime q
  let w : B →+* K := IsLocalization.map _ (T := D⁰) (RingHom.id D) q.primeCompl_le_nonZeroDivisors
  let _ := w.toAlgebra
  have : IsScalarTower D B K := IsScalarTower.of_algebraMap_eq'
    (by rw [RingHom.algebraMap_toAlgebra, IsLocalization.map_comp,RingHomCompTriple.comp_eq])
  have := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization q.primeCompl B K
  have := dvr q hq B
  let v := IsDiscreteValuationRing.maximalIdeal B
  let a := v.valuation K
  refine ⟨additive a,⟨?_,?_,?_⟩,?_,?_⟩
  · intro x
    change 0 ≤ ord (a (algebraMap D K x))
    rw [← ord_one,ord_le,IsScalarTower.algebraMap_apply D B K]
    exact v.valuation_le_one _
  · intro x hx
    change ord (a (algebraMap D K x)) = 0
    rw [IsScalarTower.algebraMap_apply D B K,show a (algebraMap B K (algebraMap D B x)) = 1 from
      v.valuation_eq_one_iff_notMem.mpr (mt (IsLocalization.AtPrime.to_map_mem_maximal_iff B q x).mp hx)]
    exact ord_one
  · intro x hx
    change 1 ≤ ord (a (algebraMap D K x))
    rw [IsScalarTower.algebraMap_apply D B K]
    exact ord_ge_one ((v.valuation_lt_one_iff_mem _).mpr
      ((IsLocalization.AtPrime.to_map_mem_maximal_iff B q x).mpr hx))
  · intro x hx
    change 0 ≤ ord (a x) at hx
    rw [← ord_one,ord_le] at hx
    obtain ⟨b,hb⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hx
    obtain ⟨⟨u,r⟩,he⟩ := IsLocalization.surj q.primeCompl b
    refine ⟨r,r.property,u,?_⟩
    change b * algebraMap D B r = algebraMap D B u at he
    rw [← hb,mul_comm,IsScalarTower.algebraMap_apply D B K,← map_mul,he,
      IsScalarTower.algebraMap_apply D B K]
  · obtain ⟨y,hy⟩ := v.valuation_exists_uniformizer K
    refine ⟨y⁻¹,?_⟩
    change ord ((v.valuation K) y⁻¹) = _
    rw [Valuation.map_inv,hy,← WithZero.exp_neg,ord_exp,neg_neg]

def polarIdeal (x : K) : Ideal D where
  carrier := {d | ∃ c : D, algebraMap D K d * x = algebraMap D K c}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro a b ⟨c,hc⟩ ⟨d,hd⟩
    exact ⟨c+d,by rw [map_add,add_mul,hc,hd,map_add]⟩
  smul_mem' := by
    rintro a b ⟨c,hc⟩
    exact ⟨a*c,by rw [smul_eq_mul,map_mul,mul_assoc,hc,map_mul]⟩

omit [IsFractionRing D K] [IsDomain D] in
theorem clear_local [IsNoetherianRing D] (q : Ideal D) [q.IsPrime] (x : K)
    (h : ∀ d ∈ q, LocalFraction q (algebraMap D K d * x)) :
    ∃ t : D, t ∉ q ∧ q ≤ polarIdeal (algebraMap D K t * x) := by
  obtain ⟨S,hS⟩ := IsNoetherian.noetherian q
  have mem (a : ↥S) : a.val ∈ q := by
    rw [← hS]
    exact Submodule.subset_span a.prop
  choose t ht c hc using (fun i : ↥S => h i.val (mem i))
  let p : q.primeCompl := ∏ i : ↥S, (⟨t i,ht i⟩ : q.primeCompl)
  refine ⟨p,p.property,?_⟩
  conv_lhs => rw [← hS]
  apply Submodule.span_le.mpr
  intro d hd
  let i : ↥S := ⟨d,hd⟩
  have hp : t i ∣ (p : D) := by
    change t i ∣ ↑(∏ j : ↥S, (⟨t j,ht j⟩ : q.primeCompl))
    rw [Submonoid.coe_finsetProd]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  obtain ⟨u,hu⟩ := hp
  refine ⟨u * c i,?_⟩
  rw [hu,map_mul,map_mul,← hc]
  change algebraMap D K d * (algebraMap D K (t i) * algebraMap D K u * x) =
    algebraMap D K u * (algebraMap D K (t i) * (algebraMap D K d * x))
  ring

theorem single_pole [IsNoetherianRing D] [IsIntegrallyClosed D]
    (q : Ideal D) [q.IsPrime] (hq : q.height = 1)
    (K : Type) [Field K] [Algebra D K] [IsFractionRing D K] :
    ∃ v : AddValuation K (WithTop ℤ), HasCenter q v ∧
      ∃ ξ : K, v ξ = (↑(-1 : ℤ) : WithTop ℤ) ∧
      ∀ p : Ideal D, p.IsPrime → p.height = 1 → p ≠ q → LocalFraction p ξ := by
  obtain ⟨v,hv,hloc,y,hy⟩ := local_order q hq K
  have hd (d : D) (hd : d ∈ q) : LocalFraction q (algebraMap D K d * y) := by
    apply hloc
    rw [v.map_mul,hy]
    calc
      (0 : WithTop ℤ) = (↑(1 : ℤ) : WithTop ℤ) + ↑(-1 : ℤ) := by
        rw [← WithTop.coe_add]
        norm_num
      _ ≤ _ := add_le_add (hv.2.2 d hd) le_rfl
  obtain ⟨t,ht,htq⟩ := clear_local q y hd
  refine ⟨v,hv,algebraMap D K t * y,by rw [v.map_mul,hv.2.1 t ht,zero_add,hy],?_⟩
  intro p hp hp1 hpq
  have hn : ¬ q ≤ p := by
    intro h
    have h2 := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne h (Ne.symm hpq))
    rw [hq,hp1] at h2
    norm_num at h2
  obtain ⟨d,hdq,hdp⟩ := Set.not_subset.mp hn
  exact ⟨d,hdp,htq hdq⟩

end RPH.DivisorOrder
