module

public import RPH.MonicDegree
public import RPH.FactorCenterSamples

@[expose] public section


/-! A bounded template for the discriminant itself, including the
division of the signed resultant by the leading coefficient. -/
noncomputable section
open Polynomial Filter Height
namespace RPH.Bounds
variable {k D : ℕ} {K : Type} [Field K]

theorem leading_divides {R : Type} [CommRing R] (p : R[X]) (n : ℕ)
    (h : p.natDegree ≤ n + 1) :
    p.coeff (n+1) ∣ (-1 : R)^(n*(n+1)/2) * resultant p p.derivative (n+1) n := by
  let I : Ideal R := Ideal.span {p.coeff (n+1)}
  let φ := Ideal.Quotient.mk I
  have hz : φ (p.coeff (n+1)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton _))
  have hd : (p.map φ).natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_map]
    by_cases he : i = n+1
    · exact he.symm ▸ hz
    rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i), map_zero]
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change φ _ = 0
  rw [_root_.map_mul, ← resultant_map_map, resultant_succ_left_deg _ _ _ _ hd,
    coeff_map, coeff_derivative, _root_.map_mul, hz, zero_mul, mul_zero, zero_mul, mul_zero]

def truncated (k D n : ℕ) : Template k (Index k) :=
  ∑ i ∈ Finset.range (n+2), monomial i ((input k D).coeff i)

theorem trunc_degree (k D n : ℕ) : (truncated k D n).natDegree ≤ n+1 :=
  natDegree_sum_le_of_forall_le _ _ fun _ hi =>
    (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

def universal_disc (k D n : ℕ) : MvPolynomial (Fin k) (ZPoly (Index k)) :=
  (leading_divides _ n (trunc_degree k D n)).choose

def disc (D : ℕ) (F : Family k K) : Params k K :=
  MvPolynomial.map (ev (coordinates (normalized F))) (universal_disc k D (F.natDegree - 1))

theorem trunc_at {F : Family k K} (hD : totalDegree F ≤ D) (n : ℕ) (hd : F.natDegree = n+1) :
    applyAt (truncated k D n) (coordinates F) = F := by
  have hi := apply_input F hD
  unfold applyAt at *
  conv_rhs => rw [F.as_sum_range, hd]
  simp only [truncated, Polynomial.map_sum, map_monomial, ← coeff_map, hi]

theorem disc_formula {F : Family k K} (hp : 1 ≤ F.natDegree) (hD : totalDegree F ≤ D) :
    (normalized F).leadingCoeff * disc D F =
      (-1) ^ ((F.natDegree - 1) * F.natDegree / 2) *
        resultant (normalized F) (normalized F).derivative F.natDegree (F.natDegree-1) := by
  have hn : F ≠ 0 := fun h => (Nat.ne_of_gt hp) (by rw [h,natDegree_zero])
  have ht := trunc_at ((normalized_degree hn).trans_le hD) (F.natDegree - 1)
    (by rw [normalized_nat hn, Nat.sub_add_cancel hp])
  unfold applyAt at ht
  let n := F.natDegree - 1
  have h := congrArg (MvPolynomial.map (ev (coordinates (normalized F))))
    (leading_divides _ n (trunc_degree k D n)).choose_spec
  rw [_root_.map_mul, _root_.map_mul, ← coeff_map, map_pow, map_neg, map_one,
      ← resultant_map_map, ← derivative_map, ht] at h
  change (-1 : Params k K)^(n*(n+1)/2) * resultant (normalized F) (normalized F).derivative (n+1) n =
    (normalized F).coeff (n+1) * disc D F at h
  rw [show n+1 = F.natDegree from Nat.sub_add_cancel hp] at h
  rw [leadingCoeff, normalized_nat hn]
  exact h.symm

theorem disc_bounds (k D : ℕ) :
    ∃ D' : ℕ, ∃ H : ℝ, ∀ (K : Type) [Field K] [NumberField K] (F : Family k K),
      F ≠ 0 → totalDegree F ≤ D → (disc D F).totalDegree ≤ D' ∧
      ∀ u, logHeight₁ ((disc D F).coeff u) / Module.finrank ℚ K ≤ H * (polyHeight F + 1) := by
  obtain ⟨D',_,H,_,hb⟩ := uniform (fun n : Fin (D+1) =>
    (X + C (universal_disc k D n.val) : Template k (Index k)))
  refine ⟨D',H,?_⟩
  intro K fld num F hn hD
  let n : Fin (D+1) := ⟨F.natDegree - 1, Nat.lt_succ_of_le
    ((Nat.sub_le _ _).trans ((natDegree_le_totalDegree F).trans hD))⟩
  let M : Family k K := X + C (disc D F)
  have h := hb K F hn n
  dsimp only [applyAt] at h
  rw [Polynomial.map_add,map_X,map_C] at h
  change totalDegree M ≤ D' ∧ polyHeight M ≤ _ at h
  have e : M.coeff 0 = disc D F := by simp [M]
  constructor
  · by_cases hzero : disc D F = 0
    · simp [hzero]
    have hz : 0 ∈ M.support := mem_support_iff.mpr (by rwa [e])
    have hdeg := (Finset.le_sup (f := fun t => t + (M.coeff t).totalDegree) hz).trans h.1
    simpa only [e,zero_add] using hdeg
  intro u
  have hm : M.Monic := monic_X_add_C _
  have hh := normalized_bound hm.ne_zero 0 u
  rw [Trace.normalized_monic hm,e] at hh
  exact (div_le_div_of_nonneg_right hh (by positivity)).trans h.2

theorem disc_nonzero [CharZero K] {F : Family k K} {z : Fin k → ℤ}
    (hp : 1 ≤ F.natDegree) (hD : totalDegree F ≤ D)
    (hd : (specialize F z).natDegree = F.natDegree) (hs : (specialize F z).Separable) :
    MvPolynomial.eval (fun i => (z i : K)) (disc D F) ≠ 0 := by
  let φ : Params k K →+* K := MvPolynomial.eval (fun i => (z i : K))
  have hn : F ≠ 0 := fun h => (Nat.ne_of_gt hp) (by rw [h,natDegree_zero])
  have hc := (certificate_test F φ hp).mpr ⟨hd,hs⟩
  have hn' : φ (certificate (normalized F)) ≠ 0 := by
    rw [normalized, cert_scale F (inv_ne_zero (pivot_ne hn)), MvPolynomial.smul_eq_C_mul,
      _root_.map_mul]
    exact mul_ne_zero (by simp [φ,pivot_ne hn]) hc
  rw [certificate, normalized_nat hn, _root_.map_mul] at hn'
  have h := congrArg φ (disc_formula hp hD)
  rw [_root_.map_mul,_root_.map_mul,map_pow,map_neg,map_one] at h
  apply (mul_ne_zero_iff.mp (show φ (normalized F).leadingCoeff * φ (disc D F) ≠ 0 from ?_)).2
  rw [h]
  exact mul_ne_zero (by simp) (mul_ne_zero_iff.mp hn').2

end RPH.Bounds
