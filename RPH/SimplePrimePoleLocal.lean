module

public import RPH.LogCenter
public import Mathlib.RingTheory.Ideal.UFD

@[expose] public section


/-! A squarefree denominator gives at most a simple pole on a
birational model whenever the center has height one. -/
noncomputable section
open IsLocalRing RPH.DivisorOrder
namespace RPH.LogForm

variable {R C L : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [CommRing C] [IsLocalRing C] [Field L] [Algebra R L] [Algebra C L]
    [IsFractionRing R L] [IsFractionRing C L]

/-- Reduce a fraction for a vanishing function at a height-one center.
Its reduced denominator is a unit and its numerator vanishes. -/
theorem vanishing_ratio (φ : R →+* C)
    (hφ : ∀ x, algebraMap C L (φ x) = algebraMap R L x)
    (p : Ideal R) (h : ∀ x, x ∈ p ↔ φ x ∈ maximalIdeal C)
    {q : R} (hq : Prime q) (he : p = Ideal.span {q})
    (δ : C) (hδ : δ ∈ maximalIdeal C) :
    ∃ a b : R, b ∉ p ∧ algebraMap R L b * algebraMap C L δ = algebraMap R L (q*a) := by
  obtain ⟨m,n,hn,hm⟩ := IsFractionRing.div_surjective R (algebraMap C L δ)
  have hn' := nonZeroDivisors.ne_zero hn
  obtain ⟨b,a,t,hcop,ht,ht'⟩ := UniqueFactorizationMonoid.exists_reduced_factors n hn' m
  have ht₀ : t ≠ 0 := left_ne_zero_of_mul (ht ▸ hn' : t*b ≠ 0)
  have ha : algebraMap R L b * algebraMap C L δ = algebraMap R L a := by
    apply mul_left_cancel₀ (IsFractionRing.to_map_eq_zero_iff.not.mpr ht₀ : algebraMap R L t ≠ 0)
    rw [← mul_assoc,← map_mul,← map_mul,ht,ht',← hm,mul_div_cancel₀]
    exact IsFractionRing.to_map_eq_zero_iff.not.mpr hn'
  have heq : φ b * δ = φ a := by
    apply IsFractionRing.injective C L
    rw [map_mul,hφ,hφ,ha]
  have hap : a ∈ p := (h _).mpr (heq ▸ (maximalIdeal C).mul_mem_left _ hδ)
  have hdiv : q ∣ a := Ideal.mem_span_singleton.mp (he ▸ hap)
  have hbp : b ∉ p := fun hb =>
    hq.not_isUnit (hcop (Ideal.mem_span_singleton.mp (he ▸ hb)) hdiv)
  obtain ⟨x,hx⟩ := hdiv
  exact ⟨x,b,hbp,hx ▸ ha⟩

theorem squarefree_center (φ : R →+* C)
    (hφ : ∀ x, algebraMap C L (φ x) = algebraMap R L x)
    (p : Ideal R) [p.IsPrime] (h : ∀ x, x ∈ p ↔ φ x ∈ maximalIdeal C)
    (hp : p.height = 1) (G : R) (hG : Squarefree G) (hg : G ∈ p)
    (δ : C) (hδ : δ ∈ maximalIdeal C) :
    (algebraMap R L G)⁻¹ * algebraMap C L δ ∈ (algebraMap C L).range := by
  obtain ⟨q,hqp,hq⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot
    (inferInstance : p.IsPrime) (p.ne_bot_of_height_eq_one hp)
  have he := Ideal.eq_span_singleton_of_height_eq_one hp hqp hq
  obtain ⟨a,b,hb,ha⟩ := vanishing_ratio φ hφ p h hq he δ hδ
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp (show G ∈ Ideal.span {q} from he ▸ hg)
  have hzp : z ∉ p := by
    intro hz'
    apply hq.not_isUnit
    apply hG
    rw [hz]
    exact mul_dvd_mul_left _ (Ideal.mem_span_singleton.mp (he ▸ hz'))
  apply regular_at_center φ _ hφ (fun x => (h x).mpr)
  refine ⟨b*z,fun hx => (inferInstance : p.IsPrime).mem_or_mem hx |>.elim hb hzp,a,?_⟩
  apply mul_left_cancel₀ (IsFractionRing.to_map_eq_zero_iff.not.mpr hG.ne_zero : algebraMap R L G ≠ 0)
  calc
    _ = algebraMap R L z * (algebraMap R L b * algebraMap C L δ) := by
      rw [map_mul,mul_left_comm (algebraMap R L G),← mul_assoc (algebraMap R L G),
        mul_inv_cancel₀ (IsFractionRing.to_map_eq_zero_iff.not.mpr hG.ne_zero),
        one_mul,mul_comm (algebraMap R L b),mul_assoc]
    _ = _ := by rw [ha,hz,map_mul,map_mul,← mul_assoc,mul_comm (algebraMap R L z)]

end RPH.LogForm
