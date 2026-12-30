module

public import RPH.GapDelta
public import Mathlib.NumberTheory.RamificationInertia.Galois

@[expose] public section


/-! The chosen finite place above a rational prime is immaterial.
Conjugation preserves both the ideal norm and the multiplicity. -/
noncomputable section
open NumberField Polynomial
open scoped Classical Pointwise
namespace RPH.SimplePrime.Gap

variable {K : Type} [Field K] [NumberField K] {p : ℕ} {v w : FinitePlace K}

theorem place_over (hp : p.Prime) (hv : v (p : K) ≠ 1) :
    v.maximalIdeal.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
  rw [Ideal.liesOver_span_iff v.maximalIdeal.isPrime.ne_top (Nat.prime_iff_prime_int.mp hp),
    map_natCast]
  exact not_not.mp (mt (place_nat_one v p).mpr hv)

variable [IsGalois ℚ K]

theorem transport_place (hp : p.Prime) (hv : v (p : K) ≠ 1) (hw : w (p : K) ≠ 1) :
    ∃ σ : K ≃ₐ[ℚ] K, ∀ y : K, IsIntegral ℤ y → v y = w (σ y) := by
  let P := v.maximalIdeal.asIdeal
  let Q := w.maximalIdeal.asIdeal
  let A := Ideal.span {(p : ℤ)}
  let _ : P.LiesOver A := place_over hp hv
  let _ : Q.LiesOver A := place_over hp hw
  have hn : P.absNorm = Q.absNorm := by
    rw [← Ideal.absNorm_pow_inertiaDeg A P,← Ideal.absNorm_pow_inertiaDeg A Q,
      Ideal.inertiaDeg_eq_of_isGaloisGroup A P Q (K ≃ₐ[ℚ] K)]
  obtain ⟨σ,hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup A P Q (K ≃ₐ[ℚ] K)
  refine ⟨σ,fun y hy => ?_⟩
  by_cases h : y = 0
  · rw [h,map_zero σ]
    exact (map_zero v.val).trans (map_zero w.val).symm
  let t : 𝓞 K := ⟨y,hy⟩
  have ht : t ≠ 0 := fun e => h (congrArg Subtype.val e)
  have ht' : σ • t ≠ 0 := by
    intro e
    apply ht
    simpa using congrArg (fun z : 𝓞 K => σ⁻¹ • z) e
  have e : multiplicity P (Ideal.span {t}) = multiplicity Q (Ideal.span {σ • t}) := by
    apply multiplicity_eq_of_emultiplicity_eq
    apply ENat.eq_of_forall_natCast_le_iff
    intro n
    have he : Q^n = σ • P^n := by
      rw [← hσ,Ideal.pointwise_smul_def,Ideal.pointwise_smul_def,Ideal.map_pow]
    rw [← pow_dvd_iff_le_emultiplicity,← pow_dvd_iff_le_emultiplicity,
      Ideal.dvd_span_singleton,Ideal.dvd_span_singleton,he,Ideal.smul_mem_pointwise_smul_iff]
  change v (t : K) = w ((σ • t : 𝓞 K) : K)
  rw [eq_inv_of_mul_eq_one_left (v.apply_mul_absNorm_pow_eq_one ht),
    eq_inv_of_mul_eq_one_left (w.apply_mul_absNorm_pow_eq_one ht'),hn,e]

def orderP (v : FinitePlace K) (p : ℕ) (y : K) : ℝ :=
  -Real.log (v y) / -Real.log (v (p : K))

def minP (x : K) (v : FinitePlace K) (p : ℕ) : ℝ :=
  twoMin (fun i : Roots x => orderP v p i.val)

omit [IsGalois ℚ K] in
theorem place_log_pos (hp : p.Prime) (hv : v (p : K) ≠ 1) :
    0 < -Real.log (v (p : K)) := by
  have hi : IsIntegral ℤ (p : K) := isIntegral_natCast p
  exact neg_pos.mpr (Real.log_neg (v.val.pos (Nat.cast_ne_zero.mpr hp.ne_zero))
    (lt_of_le_of_ne (finite_integral_le hi v) hv))

omit [IsGalois ℚ K] in
theorem orderP_self (hp : p.Prime) (hv : v (p : K) ≠ 1) :
    orderP v p (p : K) = 1 := div_self (place_log_pos hp hv).ne'

variable {x : K}

theorem minP_le (hp : p.Prime) (hv : v (p : K) ≠ 1) (hw : w (p : K) ≠ 1)
    (hi : IsIntegral ℤ x) (hd : 1 < Fintype.card (Roots x)) :
    minP x w p ≤ minP x v p := by
  obtain ⟨σ,hσ⟩ := transport_place hp hv hw
  let q := minpoly ℚ x
  let : Fact ((q.map (algebraMap ℚ K)).Splits) := ⟨Normal.splits inferInstance _⟩
  let e : Equiv.Perm (Roots x) := Gal.galActionHom q K (Gal.restrict q K σ)
  have ho (i : Roots x) : orderP v p i.val = orderP w p (e i).val := by
    have ee : (e i).val = σ i.val := Gal.galActionHom_restrict q K σ i
    rw [orderP,orderP,ee,hσ _ (root_int hi i),hσ _ (isIntegral_natCast p),map_natCast]
  obtain ⟨i,j,hij,h⟩ := twoMin_eq (fun i : Roots x => orderP v p i.val) hd
  rw [minP,minP,h,ho,ho]
  exact twoMin_le _ (e.injective.ne hij)

theorem minP_independent (hp : p.Prime) (hv : v (p : K) ≠ 1) (hw : w (p : K) ≠ 1)
    (hi : IsIntegral ℤ x) (hd : 1 < Fintype.card (Roots x)) :
    minP x v p = minP x w p :=
  le_antisymm (minP_le hp hw hv hi hd) (minP_le hp hv hw hi hd)

omit [IsGalois ℚ K] in
theorem atDelta_eq (hp : p.Prime) (hv : v (p : K) ≠ 1)
    (hd : 1 < Fintype.card (Roots x)) :
    atDelta (fun i : Roots x => i.val) v = minP x v p * -Real.log (v (p : K)) := by
  have h := place_log_pos hp hv
  let a (i : Roots x) := -Real.log (v i.val)
  let b (i : Roots x) := orderP v p i.val
  change twoMin a = twoMin b * _
  apply le_antisymm
  · obtain ⟨i,j,hij,e⟩ := twoMin_eq b hd
    rw [e]
    change twoMin a ≤ (a i / _ + a j / _) * _
    rw [← add_div,div_mul_cancel₀ _ h.ne']
    exact twoMin_le a hij
  · obtain ⟨i,j,hij,e⟩ := twoMin_eq a hd
    rw [e]
    apply (le_div_iff₀ h).mp
    rw [add_div]
    exact twoMin_le b hij

end RPH.SimplePrime.Gap
