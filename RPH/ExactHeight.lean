module

public import RPH.CenterUniform
public import ArithmeticHeights.Duality

@[expose] public section


/-! The monic test for zeros preserves projective height exactly. -/
noncomputable section
open Polynomial Filter
open scoped Classical
namespace RPH.Bounds
variable {k D : ℕ} {K : Type} [Field K] [NumberField K]

/-- Each nonzero coefficient may be copied from the second polynomial
with either sign. Several positions are allowed to use the same source. -/
theorem polyHeight_le_of_signed_coeff {F G : Family k K}
    (h : ∀ n d, (F.coeff n).coeff d ≠ 0 → ∃ m b,
      (F.coeff n).coeff d = (G.coeff m).coeff b ∨
      (F.coeff n).coeff d = -(G.coeff m).coeff b) :
    polyHeight F ≤ polyHeight G := by
  have hm (i : ↥(coeffIndex F)) : ∃ j : ↥(coeffIndex G),
      coeffTuple F i = coeffTuple G j ∨ coeffTuple F i = -coeffTuple G j := by
    have hn := MvPolynomial.mem_support_iff.mp (Finset.mem_sigma.mp i.property).2
    obtain ⟨m,b,he⟩ := h _ _ hn
    have hb : (G.coeff m).coeff b ≠ 0 := by
      intro hz
      exact hn (by rcases he with he | he <;> simp [he,hz])
    have hg : G.coeff m ≠ 0 := fun hz => hb (by rw [hz]; simp)
    exact ⟨⟨⟨m,b⟩,Finset.mem_sigma.mpr
      ⟨mem_support_iff.mpr hg,MvPolynomial.mem_support_iff.mpr hb⟩⟩,he⟩
  choose f hf using hm
  have he : Height.logHeight (coeffTuple F) =
      Height.logHeight (coeffTuple G ∘ f) := Height.logHeight_eq_of_forall_eq_or_eq_neg hf
  unfold polyHeight
  rw [he]
  exact div_le_div_of_nonneg_right (Height.logHeight_comp_le _ _) (Nat.cast_nonneg _)

/-- The extra leading one duplicates a coefficient already present in P.
All the coefficients from P change sign. -/
theorem polyHeight_power_of_coeff_one (D : ℕ) {P : Params k K} {b : Fin k →₀ ℕ}
    (hb : P.coeff b = 1) :
    polyHeight (X^(D+1) - C P) = polyHeight (C P) := by
  apply le_antisymm
  · apply polyHeight_le_of_signed_coeff
    intro n d hn
    by_cases h : n = D+1
    · subst n
      have he : (X^(D+1) - C P).coeff (D+1) = 1 := by
        simp [coeff_sub,coeff_X_pow]
      rw [he,MvPolynomial.coeff_one] at hn ⊢
      split at hn
      · rename_i hd
        exact ⟨0,b,Or.inl (by rw [ite_eq_left hd,coeff_C_zero,hb])⟩
      · exact (hn rfl).elim
    · exact ⟨n,d,Or.inr (by rw [coeff_sub,coeff_X_pow,ite_eq_right h,zero_sub,
        MvPolynomial.coeff_neg])⟩
  · apply polyHeight_le_of_signed_coeff
    intro n d hn
    have h : n = 0 := by
      by_contra h
      rw [coeff_C,ite_eq_right h] at hn
      exact hn (by simp)
    subst n
    exact ⟨0,d,Or.inr (by simp [coeff_sub,coeff_X_pow])⟩

/-- The division is by the same pivot as in the moving root test.
The degree bound and the existence of a zero are unnecessary for this equality. -/
theorem polyHeight_power_normalized (D : ℕ) {A : Params k K} (ha : A ≠ 0) :
    polyHeight (X^(D+1) - C ((pivot (C A))⁻¹ • A)) = polyHeight (C A) := by
  have hn : C A ≠ 0 := C_ne_zero.mpr ha
  have hp := normalized_pivot hn
  rw [normalized,smul_C,pivot,leadingCoeff_C] at hp
  refine (polyHeight_power_of_coeff_one D hp).trans ?_
  rw [← smul_C]
  exact polyHeight_normalized hn

omit [NumberField K] in
theorem totalDegree_power_test {P : Params k K} (hd : P.totalDegree ≤ D) :
    totalDegree (X^(D+1) - C P) = D+1 := by
  have hl := natDegree_le_totalDegree (X^(D+1) - C P)
  rw [natDegree_X_pow_sub_C] at hl
  refine le_antisymm ?_ hl
  apply Finset.sup_le
  intro n hn
  rcases eq_or_ne n 0 with rfl | h
  · simp only [coeff_sub,coeff_X_pow,Nat.zero_ne_add_one,↓reduceIte,coeff_C_zero,
      zero_sub,MvPolynomial.totalDegree_neg,zero_add]
    exact hd.trans (Nat.le_succ _)
  have he : n = D+1 := by
    by_contra h'
    exact mem_support_iff.mp hn (by rw [coeff_sub,coeff_X_pow,ite_eq_right h',coeff_C,ite_eq_right h,sub_zero])
  subst n
  simp [coeff_sub,coeff_X_pow]

/-- A zero gives a monic separable test with no generic root.
The same polynomial realizes the degree, height and specialized root assertions. -/
theorem power_test_of_zero {B : ℕ} {A : Params k K} (hb : Module.finrank ℚ K ≤ B)
    (hd : A.totalDegree ≤ D) (ha : A ≠ 0) (z : Fin k → ℤ)
    (hz : MvPolynomial.eval (fun i => (z i : K)) A = 0) :
    let P := (pivot (C A))⁻¹ • A
    let R := X^(D+1) - C P
    (∀ c : K, P ≠ MvPolynomial.C c) ∧ Admissible B (D+1) R ∧ R.Monic ∧
      (∀ y, ¬(generic R).IsRoot y) ∧ polyHeight R = polyHeight (C A) ∧
      (specialize R z).IsRoot 0 := by
  intro P R
  have hp := inv_ne_zero (pivot_ne (C_ne_zero.mpr ha))
  have hp' : P ≠ 0 := smul_ne_zero hp ha
  have hP : P.totalDegree ≤ D := by
    simpa only [P,MvPolynomial.totalDegree,MvPolynomial.support_smul_eq hp] using hd
  have hz' : MvPolynomial.eval (fun i => (z i : K)) P = 0 := by
    simp only [P,MvPolynomial.smul_eq_C_mul,map_mul,hz,mul_zero]
  have hs : (generic R).Separable := by
    dsimp only [R]
    rw [generic,Polynomial.map_sub,Polynomial.map_pow,map_X,map_C]
    exact separable_X_pow_sub_C _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero D))
      (mt IsFractionRing.to_map_eq_zero_iff.mp hp')
  have hdeg : 1 ≤ R.natDegree := by
    dsimp only [R]
    rw [natDegree_X_pow_sub_C]
    omega
  refine ⟨?_,⟨hb,hdeg,natDegree_le_totalDegree _,(totalDegree_power_test hP).le,hs⟩,
    monic_X_pow_sub_C P (Nat.succ_ne_zero _),not_power P hp' hP z hz',
    polyHeight_power_normalized D ha,?_⟩
  · intro c he
    rw [he,MvPolynomial.eval_C] at hz'
    exact hp' (by rw [he,hz',map_zero])
  · dsimp only [R]
    rw [IsRoot.def,specialize,Polynomial.map_sub,Polynomial.map_pow,map_X,map_C,eval_sub,
      eval_pow,eval_X,eval_C,zero_pow (Nat.succ_ne_zero _),hz',sub_zero]

variable {a : ℕ → Fin k → ℝ}

/-- The tolerance for degree D+1 works unchanged in the nonvanishing test. -/
theorem nonvanishingAt_exact (hr : RootExclusionAt a) : MovingNonzeroAt a := by
  intro B D hB _
  obtain ⟨η,hη,hN⟩ := hr B (D+1) hB (Nat.succ_pos _)
  refine ⟨η,hη,?_⟩
  filter_upwards [hN] with m hm
  intro z K fld num A hb hd ha hc hz
  obtain ⟨_,hf,hmon,hn,hh,hs⟩ := power_test_of_zero hb hd ha z hz
  apply hm z K _ hf hmon hn _ 0 hs
  unfold costAt
  rw [hh]
  exact hc

/-- Use the exact test for regularity before applying the resolvent test. -/
theorem uniform_of_root_exclusionAt_exact (hr : RootExclusionAt a) : UniformAt a :=
  uniform_from_resolventsAt
    (regular_of_nonzeroAt (nonvanishingAt_exact hr) (fun B D _ _ => resultant_bounds k B D))
    hr (fun B D _ _ => resolvent_construction k B D)

theorem uniform_of_rationalAt_exact (hq : Conjugate.RationalRootsAt a) : UniformAt a :=
  uniform_of_root_exclusionAt_exact (Conjugate.root_exclusionAt hq Conjugate.small_basis
    (fun B D _ _ => Trace.product_size k B D))

theorem uniform_of_irreducibleAt_exact (hi : IrreducibleRootsAt a) : UniformAt a :=
  uniform_of_rationalAt_exact (rational_of_irreducibleAt hi)

end RPH.Bounds
