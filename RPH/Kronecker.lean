module

public import RPH.TraceEstimate
public import Mathlib.Algebra.BigOperators.Finsupp.Fin

@[expose] public section


/-! A Kronecker substitution retaining each scalar coefficient of a bounded
family. The main variable occupies the highest digit to preserve monicity. -/
noncomputable section
open Polynomial Height
open scoped Classical
namespace RPH.Factor
variable {k D : ℕ} {F G : Family k ℚ}

abbrev flat (F : Family k ℚ) := (MvPolynomial.finSuccEquiv ℚ k).symm F

theorem flat_coeff (m : Fin (k+1) →₀ ℕ) :
    (flat F).coeff m = (F.coeff (m 0)).coeff m.tail := by
  simpa only [flat,AlgEquiv.apply_symm_apply,Finsupp.cons_tail] using
    (MvPolynomial.finSuccEquiv_coeff_coeff m.tail (flat F) (m 0)).symm

theorem flat_total (F : Family k ℚ) : (flat F).totalDegree = totalDegree F := by
  apply le_antisymm
  · apply Finset.sup_le
    intro m hm
    rw [MvPolynomial.mem_support_iff,flat_coeff] at hm
    have hn : m 0 ∈ F.support := mem_support_iff.mpr fun e => hm (by simp [e])
    have hl := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hm)
    have he := Finsupp.sum_cons k m.tail (m 0)
    rw [Finsupp.cons_tail] at he
    rw [he]
    exact (Nat.add_le_add_left hl _).trans
      (Finset.le_sup (f := fun n => n + (F.coeff n).totalDegree) hn)
  apply Finset.sup_le
  intro i hi
  have h := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le (flat F) i
    (by simpa only [flat,AlgEquiv.apply_symm_apply] using mem_support_iff.mp hi)
  simpa only [flat,AlgEquiv.apply_symm_apply,add_comm] using h

theorem dvd_degree (hf : F ≠ 0) (hd : G ∣ F) : totalDegree G ≤ totalDegree F := by
  rw [← flat_total,← flat_total F]
  exact MvPolynomial.totalDegree_le_of_dvd_of_isDomain 
    (_root_.map_dvd (MvPolynomial.finSuccEquiv ℚ k).symm hd) (by simpa [flat] using hf)

def digits (D : ℕ) (m : Fin k →₀ ℕ) : ℕ := ∑ i, (D+1)^i.val * m i

theorem digit_step (m : Fin (k+1) →₀ ℕ) :
    digits D m = m 0 + (D+1) * digits D m.tail := by
  simp only [digits,Fin.sum_univ_succ,Fin.val_zero,pow_zero,one_mul,Fin.val_succ,
    pow_succ',Finsupp.tail_apply,Finset.mul_sum,mul_assoc]

theorem digit_lt (m : Fin k →₀ ℕ) (h : ∀ i, m i ≤ D) :
    digits D m < (D+1)^k := by
  induction k with
  | zero => simp [digits]
  | succ k ih =>
    rw [digit_step,pow_succ']
    have hl := Nat.mul_le_mul_left (D+1) (ih m.tail fun i => h i.succ)
    rw [Nat.mul_succ] at hl
    have := h 0
    omega

theorem digit_inj (m n : Fin k →₀ ℕ) (hm : ∀ i, m i ≤ D) (hn : ∀ i, n i ≤ D)
    (e : digits D m = digits D n) : m = n := by
  induction k with
  | zero => ext i;exact Fin.elim0 i
  | succ k ih =>
    rw [digit_step,digit_step n] at e
    have h := congrArg (fun j => j % (D+1)) e
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hm 0)),
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hn 0))] at h
    rw [h] at e
    have he := ih m.tail n.tail (fun i => hm i.succ) (fun i => hn i.succ)
      (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < D+1) (Nat.add_left_cancel e))
    calc
      m = Finsupp.cons (m 0) m.tail := (Finsupp.cons_tail _).symm
      _ = n := by rw [h,he,Finsupp.cons_tail]

def weight (D : ℕ) (i : Fin (k+1)) : ℕ :=
  Fin.cases ((D+1)^k) (fun j => (D+1)^j.val) i

def key (D : ℕ) (m : Fin (k+1) →₀ ℕ) : ℕ := ∑ i, weight D i * m i

theorem key_eq (m : Fin (k+1) →₀ ℕ) :
    key D m = digits D m.tail + (D+1)^k * m 0 := by
  rw [add_comm]
  simp [key,digits,weight,Fin.sum_univ_succ,Finsupp.tail_apply]

theorem digits_ok (hf : totalDegree F ≤ D) {m : Fin (k+1) →₀ ℕ}
    (hm : m ∈ (flat F).support) (i : Fin k) : m.tail i ≤ D :=
  (MvPolynomial.monomial_le_degreeOf i.succ hm).trans
    (((flat F).degreeOf_le_totalDegree _).trans ((flat_total F).le.trans hf))

theorem key_inj (hf : totalDegree F ≤ D) :
    Set.InjOn (key (k := k) D) ↑(flat F).support := by
  intro m hm n hn e
  have h := digits_ok hf hm
  have h' := digits_ok hf hn
  rw [key_eq,key_eq n] at e
  have hmn := congrArg (fun j => j % (D+1)^k) e
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (digit_lt _ h),
    Nat.mod_eq_of_lt (digit_lt _ h')] at hmn
  rw [hmn] at e
  have he := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (D+1)^k) (Nat.add_left_cancel e)
  calc
    m = Finsupp.cons (m 0) m.tail := (Finsupp.cons_tail _).symm
    _ = n := by rw [he,digit_inj _ _ h h' hmn,Finsupp.cons_tail]

def encode (D k : ℕ) : Family k ℚ →+* ℚ[X] :=
  (MvPolynomial.eval₂Hom C fun i => (X : ℚ[X])^(weight D i)).comp
    (MvPolynomial.finSuccEquiv ℚ k).symm.toRingEquiv.toRingHom

theorem encode_sum (D : ℕ) (F : Family k ℚ) :
    encode D k F = ∑ m ∈ (flat F).support, monomial (key D m) ((flat F).coeff m) := by
  change MvPolynomial.eval₂Hom C _ (flat F) = _
  conv_lhs => arg 2; rw [(flat F).as_sum]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.eval₂Hom_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [← pow_mul,Finset.prod_pow_eq_pow_sum,key,C_mul_X_pow_eq_monomial]

theorem key_coeff (hf : totalDegree F ≤ D) {m : Fin (k+1) →₀ ℕ} (hm : m ∈ (flat F).support) :
    (encode D k F).coeff (key D m) = (flat F).coeff m := by
  rw [encode_sum,finsetSum_coeff,Finset.sum_eq_single_of_mem _ hm]
  · simp
  intro n hn ne
  exact coeff_monomial.trans (ite_eq_right (fun h => ne (key_inj hf hn hm h)))

theorem support_image {i : ℕ} (hi : i ∈ (encode D k F).support) :
    ∃ m ∈ (flat F).support, key D m = i := by
  by_contra! h
  rw [mem_support_iff,encode_sum,finsetSum_coeff] at hi
  exact hi (Finset.sum_eq_zero fun m hm => coeff_monomial.trans (ite_eq_right (h _ hm)))

theorem encode_monic (hm : F.Monic) (hf : totalDegree F ≤ D) :
    (encode D k F).Monic ∧ (encode D k F).natDegree ≤ (D+1)^k * D := by
  have hd : (encode D k F).natDegree ≤ (D+1)^k * F.natDegree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    by_contra he
    obtain ⟨m,h,rfl⟩ := support_image (mem_support_iff.mpr he)
    have hn := MvPolynomial.mem_support_iff.mp h
    rw [flat_coeff] at hn
    have hl := le_natDegree_of_ne_zero (show F.coeff (m 0) ≠ 0 from fun e => hn (by simp [e]))
    rw [key_eq] at hi
    rcases hl.eq_or_lt with eq|lt
    · rw [eq,hm.coeff_natDegree] at hn
      have hz := MvPolynomial.mem_support_iff.mpr hn
      rw [MvPolynomial.support_one,Finset.mem_singleton] at hz
      simp [hz,eq,digits] at hi
    have hlt := Nat.mul_le_mul_left ((D+1)^k) lt
    rw [Nat.mul_succ] at hlt
    have hv := digit_lt m.tail (digits_ok hf h)
    omega
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one _ hd ?_,
    hd.trans (Nat.mul_le_mul_left _ ((natDegree_le_totalDegree _).trans hf))⟩
  let m := Finsupp.cons F.natDegree (0 : Fin k →₀ ℕ)
  have hc : (flat F).coeff m = 1 := by simp [flat_coeff,m,hm.coeff_natDegree]
  have hk : key D m = (D+1)^k * F.natDegree := by simp [key_eq,m,digits]
  rw [← hk,key_coeff hf (MvPolynomial.mem_support_iff.mpr (hc ▸ one_ne_zero)),hc]

theorem encode_height (hm : F.Monic) (hf : totalDegree F ≤ D) (i : ℕ) :
    logHeight₁ ((encode D k F).coeff i) ≤ polyHeight F := by
  by_cases hi : (encode D k F).coeff i = 0
  · rw [hi,logHeight₁_zero]
    exact polyHeight_nonneg F
  obtain ⟨m,h,rfl⟩ := support_image (mem_support_iff.mpr hi)
  rw [key_coeff hf h,flat_coeff,polyHeight,Module.finrank_self,Nat.cast_one,div_one]
  simpa only [Trace.normalized_monic hm] using Bounds.normalized_bound hm.ne_zero (m 0) m.tail

end RPH.Factor
