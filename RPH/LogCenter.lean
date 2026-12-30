module

public import RPH.PureParameter

@[expose] public section


/-! An interior pole can have only the chosen height-one center, or
a center of larger codimension, on the normalized affine cover. -/
noncomputable section
open IsLocalRing RPH.DivisorOrder
namespace RPH.LogForm
variable {A B L : Type} [CommRing A] [CommRing B] [IsLocalRing B] [Field L]
    [Algebra A L] {η : L} {p : Ideal A}

theorem regular_at_center (φ : A →+* B) (γ : B →+* L)
    (hφ : ∀ x, γ (φ x) = algebraMap A L x)
    (hp : ∀ x, φ x ∈ maximalIdeal B → x ∈ p) (hf : LocalFraction p η) : η ∈ γ.range := by
  obtain ⟨r,hr,a,ha⟩ := hf
  obtain ⟨u,hu⟩ := notMem_maximalIdeal.mp (mt (hp r) hr)
  refine ⟨(u⁻¹ : Bˣ) * φ a,?_⟩
  rw [map_mul,hφ,← ha,← hφ r,← hu,← mul_assoc,← map_mul,Units.inv_mul,map_one,one_mul]

theorem pole_center [IsDomain A] [IsFractionRing A L] (φ : A →+* B) (γ : B →+* L)
    (hφ : ∀ x, γ (φ x) = algebraMap A L x) (hη : η ∉ γ.range)
    [p.IsPrime] (hp : ∀ x, φ x ∈ maximalIdeal B → x ∈ p)
    (q : Ideal A) (hq : ∀ r : Ideal A, r.IsPrime → r.height = 1 → r ≠ q → LocalFraction r η) :
    1 ≤ p.height ∧ (p.height = 1 → p = q) := by
  have h : ¬LocalFraction p η := mt (regular_at_center φ γ hφ hp) hη
  refine ⟨?_,fun h1 => Classical.byContradiction fun hn => h (hq p inferInstance h1 hn)⟩
  have hn : p ≠ ⊥ := by
    intro he
    apply h
    obtain ⟨a,b,hb,he'⟩ := IsFractionRing.div_surjective A η
    refine ⟨b,by rw [he]; exact nonZeroDivisors.ne_zero hb,a,?_⟩
    rw [← he',mul_comm,div_mul_cancel₀]
    exact IsFractionRing.to_map_eq_zero_iff.not.mpr (nonZeroDivisors.ne_zero hb)
  simpa [Order.one_le_iff_ne_zero] using hn

end RPH.LogForm
