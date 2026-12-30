module

public import RPH.EdgeRank

@[expose] public section


/-! The two possibilities for the failure of a single coordinate. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace RPH.Edge
variable {K : Type} [Field K] [NumberField K] {s : K →ₐ[ℚ] ℂ} {x : K} {a : ℝ}

theorem lift_norm (he : s x = a) (ha : 1 < a) : 1 < ‖s x‖ := by
  rw [he,Complex.norm_real,Real.norm_of_nonneg (by linarith)]
  exact ha

theorem lift_integral (he : s x = a) : IsIntegral ℤ x ↔ IsIntegral ℤ a := by
  rw [← isIntegral_algHom_iff (s.restrictScalars ℤ) s.injective]
  change IsIntegral ℤ (s x) ↔ _
  rw [he]
  exact isIntegral_algebraMap_iff (A := ℝ)

theorem lift_minpoly (he : s x = a) : minpoly ℚ x = minpoly ℚ a := by
  rw [← minpoly.algHom_eq s s.injective,he]
  exact minpoly.algebraMap_eq (algebraMap ℝ ℂ).injective a

theorem lift_pow (he : s x = a) (n : ℕ) : s (x^n) = (↑(a^n) : ℂ) := by
  rw [map_pow,he,Complex.ofReal_pow]

theorem lift_nonzero (hx : 1 < ‖s x‖) : x ≠ 0 := by
  intro e
  norm_num [e] at hx

theorem integer_of_degree_one (hi : IsIntegral ℤ x) (hd : (minpoly ℚ x).natDegree = 1) :
    ∃ z : ℤ, x = z := by
  obtain ⟨q,rfl⟩ := minpoly.natDegree_eq_one_iff.mp hd
  obtain ⟨z,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_algebraMap_iff.mp hi)
  exact ⟨z,by simp⟩

theorem degree_one_of_integer (z : ℤ) : (minpoly ℚ (z:K)).natDegree = 1 :=
  minpoly.natDegree_eq_one_iff.mpr ⟨(z:ℚ),by simp⟩

theorem no_small_integer (z : ℤ) (hn : (z:K) ≠ 0) (s : K →ₐ[ℚ] ℂ) :
    1 ≤ ‖s (z:K)‖ := by
  have hz : z ≠ 0 := by exact_mod_cast hn
  rw [map_intCast,Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hz

theorem integer_nonunit (hx : 1 < ‖s x‖) (z : ℤ) (he : x = z) :
    ¬ IsIntegral ℤ x⁻¹ := by
  intro hi
  have hd : (minpoly ℚ x⁻¹).natDegree = 1 := by
    refine minpoly.natDegree_eq_one_iff.mpr ⟨(z:ℚ)⁻¹,?_⟩
    simp [he]
  obtain ⟨u,hu⟩ := integer_of_degree_one hi hd
  have hh := no_small_integer u (hu ▸ inv_ne_zero (lift_nonzero hx)) s
  rw [← hu,map_inv₀,norm_inv] at hh
  exact (inv_lt_one_of_one_lt₀ hx).not_ge hh

theorem integer_rank (hx : 1 < ‖s x‖) (z : ℤ) (he : x = z) :
    conjugateRank s x = 1 := by
  have hn := integer_nonunit hx z he
  subst x
  have hc : ¬ Circle s (z:K) := by
    rintro ⟨σ,hσ⟩
    rw [map_intCast] at hσ
    exact hx.ne' hσ
  unfold Circle at hc
  simp only [conjugateRank,ite_eq_right hc,ite_eq_right hn,degree_one_of_integer]

variable [IsGalois ℚ K]

/-- In degree two the nontrivial conjugate of a unit is its inverse up to sign. -/
theorem quadratic_unit (hx : 1 < ‖s x‖) (hi : IsIntegral ℤ x) (hu : IsIntegral ℤ x⁻¹)
    (hd : (minpoly ℚ x).natDegree = 2) (σ : K ≃ₐ[ℚ] K) (hne : σ x ≠ x) :
    (σ x = x⁻¹ ∨ σ x = -x⁻¹) ∧ ‖s (σ x)‖ < 1 := by
  let p := minpoly ℚ x
  let : Fact ((p.map (algebraMap ℚ K)).Splits) := ⟨Normal.splits inferInstance _⟩
  let y : p.rootSet K := ⟨σ x,rootSet_mapsTo σ.toAlgHom (principal x).property⟩
  have hne' : principal x ≠ y := fun e => hne (congrArg Subtype.val e.symm)
  have hpair : ({principal x,y} : Finset (p.rootSet K)) = univ := by
    apply Finset.eq_of_subset_of_card_le (subset_univ _)
    rw [card_pair hne',card_univ,card_roots,hd]
  have h := (Rank.product_unit_iff (minpoly.irreducible (Algebra.IsIntegral.isIntegral x))
    (β := principal x) (lift_nonzero hx) hi).mpr hu
  rw [← hpair,Finset.prod_pair hne'] at h
  change (x * σ x)^2 = 1 at h
  have hp : σ x = x⁻¹ ∨ σ x = -x⁻¹ := by
    rcases sq_eq_one_iff.mp h with h|h
    · left; apply mul_left_cancel₀ (lift_nonzero hx); rw [h,mul_inv_cancel₀ (lift_nonzero hx)]
    · right; apply mul_left_cancel₀ (lift_nonzero hx); rw [h,mul_neg,mul_inv_cancel₀ (lift_nonzero hx)]
  refine ⟨hp,?_⟩
  rcases hp with h|h <;> simp only [h,map_neg,map_inv₀,norm_neg,norm_inv] <;>
    exact inv_lt_one_of_one_lt₀ hx

theorem quadratic_rank (hx : 1 < ‖s x‖) (hi : IsIntegral ℤ x) (hu : IsIntegral ℤ x⁻¹)
    (hd : (minpoly ℚ x).natDegree = 2) :
    Small s x ∧ ¬Circle s x ∧ conjugateRank s x = 1 := by
  have hs := quadratic_unit hx hi hu hd
  have hc : ¬Circle s x := by
    rintro ⟨σ,hσ⟩
    by_cases e : σ x = x
    · exact hx.ne' (e ▸ hσ)
    · exact (hs σ e).2.ne hσ
  refine ⟨fun σ e => (hs σ e).2.le,hc,?_⟩
  unfold Circle at hc
  simp [conjugateRank,hc,hu,hd]

/-- The exceptional rank does not change on a further positive power. -/
theorem rank_at_exceptional (hx : 1 < ‖s x‖) {n : ℕ} (he : Exceptional s x n) :
    ∃ h, IsLeast {m | Exceptional s x m} h ∧ conjugateRank s (x^h) = conjugateRank s (x^n) := by
  have hn := lift_nonzero hx
  obtain ⟨hp,hi,hd⟩ := (exceptional_iff s hn n).mp he
  have hh := Nat.pos_of_dvd_of_pos hd hp
  have hmin := least_exceptional s hn hi hh
  obtain ⟨j,rfl⟩ := hd
  have hj : 0 < j := Nat.pos_of_mul_pos_left hp
  refine ⟨_,hmin,?_⟩
  have hx' : 1 < ‖s (x^Rank.collapse s x)‖ := by
    rw [map_pow,norm_pow]; exact one_lt_pow₀ hx hh.ne'
  rw [pow_mul,power_rank hx' hmin.1.2.2 hj]

end RPH.Edge
