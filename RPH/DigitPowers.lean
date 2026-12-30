module

public import RPH.CenterRoots
public import RPH.Applications

@[expose] public section


/-! The integer formed by the initial digits of a positive algebraic
irrational eventually avoids perfect powers of every exponent. -/
noncomputable section
open Polynomial Filter RPH.Applications
namespace RPH.Digits

def variableTerm : Params 1 ℚ := MvPolynomial.X 0

theorem variable_prime : Prime variableTerm := MvPolynomial.X_prime

def family (n : ℕ) (s : ℤ) : Family 1 ℚ :=
  X^n - C (MvPolynomial.C (s : ℚ) * variableTerm)

theorem digit_irreducible {n : ℕ} (hn : 0 < n) {s : ℤ} (hs : s ≠ 0) :
    Irreducible (generic (family n s)) :=
  binomial_irreducible (prime_mul_iff.mpr (.inr
    ⟨(isUnit_iff_ne_zero.mpr (show (s : ℚ) ≠ 0 by exact_mod_cast hs)).map
      MvPolynomial.C,variable_prime⟩)) hn

@[simp] theorem digit_degree (n : ℕ) (s : ℤ) : (family n s).natDegree = n :=
  natDegree_X_pow_sub_C

theorem digit_totalDegree (n : ℕ) (s : ℤ) (hn : 2 ≤ n) :
    totalDegree (family n s) ≤ n := by
  apply Finset.sup_le
  intro i hi
  have hi' := mem_support_iff.mp hi
  have c : (family n s).coeff i =
      (if i = n then 1 else 0) - (if i = 0 then MvPolynomial.C (s : ℚ) * variableTerm else 0) := by
    rw [family,coeff_sub,coeff_X_pow,coeff_C]
  rw [c] at hi' ⊢
  by_cases eq : i = 0
  · subst i
    simp only [ite_eq_right (show 0 ≠ n by omega), ite_true,zero_sub,
      MvPolynomial.totalDegree_neg,zero_add]
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    simp only [variableTerm,MvPolynomial.totalDegree_X]
    omega
  · by_cases e : i = n
    · simp [e,show n ≠ 0 by omega]
    · simp [eq,e] at hi'

theorem digit_height {n : ℕ} (hn : 0 < n) {s : ℤ} (hs : s ≠ 0) :
    polyHeight (family n s) ≤ Real.log |(s:ℝ)| := by
  classical
  have lead : (family n s).coeff n = 1 := by
    rw [family,coeff_sub,coeff_X_pow,coeff_C,ite_eq_right hn.ne',ite_eq_left rfl,sub_zero]
  have imem : Sigma.mk n (0 : Fin 1 →₀ ℕ) ∈ coeffIndex (family n s) := by
    simp [coeffIndex,mem_support_iff,lead]
  rw [polyHeight, Module.finrank_self, Nat.cast_one, div_one]
  apply sparse_height _ ⟨⟨n,0⟩,imem⟩ (by simp [coeffTuple, lead]) s hs
  rintro ⟨⟨k,d⟩,_⟩
  by_cases e : k = n
  · subst k
    simp only [coeffTuple,lead,MvPolynomial.coeff_one]
    split <;> simp
  by_cases z : k = 0
  · subst k
    simp only [coeffTuple,family,coeff_sub,coeff_X_pow,ite_eq_right e,coeff_C_zero,
      zero_sub,MvPolynomial.coeff_neg,MvPolynomial.coeff_C_mul,variableTerm,
      MvPolynomial.coeff_X]
    split_ifs <;> simp
  simp only [coeffTuple,family,coeff_sub,coeff_X_pow,coeff_C,ite_eq_right e,ite_eq_right z]
  simp


def w (b α : ℝ) : ℕ → Fin 1 → ℝ := fun m _ => α * b^m

def number (b α : ℝ) (m : ℕ) : ℤ := ⌊α * b^m⌋

theorem variable_eval (b α : ℝ) (m : ℕ) :
    MvPolynomial.eval (fun i => (floorSeqAt (w b α) m i : ℚ)) variableTerm =
      (number b α m : ℚ) := by
  simp [variableTerm, floorSeqAt, w, number]

theorem digit_root {base α : ℝ} {m n : ℕ} {s y : ℤ}
    (eq : y^n = s * number base α m) :
    (specialize (family n s) (floorSeqAt (w base α) m)).IsRoot (y:ℚ) := by
  rw [IsRoot.def,specialize,family,Polynomial.map_sub,Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_C,map_mul,MvPolynomial.eval_C,variable_eval]
  simp only [eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero]
  exact_mod_cast eq

/-- The coefficient s may move with time. This also bounds the squarefree
part, as s*D is a square whenever D=s*b². -/
theorem moving_square {base α : ℝ} (U : UniformAt (w base α)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop,
       ∀ s b : ℤ, s ≠ 0 → b^2 = s * number base α m → c*m < Real.log |(s:ℝ)| := by
  obtain ⟨c,hc,hN⟩ := irreducible_of_uniformAt U 2 (by decide)
  refine ⟨c,hc,?_⟩
  filter_upwards [hN] with m h
  intro s b hs hb
  by_contra! hlog
  exact h _ (family 2 s) (by simp) (digit_totalDegree 2 s le_rfl)
    (digit_irreducible (by decide) hs) (by
      rw [logErrorAt_floor,zero_add]
      exact (digit_height (by decide) hs).trans hlog)
    b (digit_root hb)

theorem fixed_power {base α : ℝ} (U : UniformAt (w base α)) (n : ℕ) (hn : 2 ≤ n) :
    ∀ᶠ m : ℕ in atTop, ∀ y : ℤ, number base α m ≠ y^n := by
  obtain ⟨c,hc,hN⟩ := irreducible_of_uniformAt U n (by omega)
  filter_upwards [hN] with m h
  intro y eq
  have cost : logErrorAt (w base α) m (floorSeqAt (w base α) m) +
      polyHeight (family n 1) ≤ c*m := by
    rw [logErrorAt_floor,zero_add]
    refine (digit_height (by omega) one_ne_zero).trans ?_
    simp
    positivity
  exact h _ (family n 1) (by simpa) (digit_totalDegree n 1 hn)
    (digit_irreducible (by omega) one_ne_zero) cost y (digit_root (by rw [one_mul,eq]))

/-- Exponential growth of the integer s in any representation D=s*b². -/
theorem squarepart_growth {base α : ℝ} (U : UniformAt (w base α)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop,
       ∀ s b : ℤ, s ≠ 0 → number base α m = s * b^2 → c*m < Real.log |(s:ℝ)| := by
  obtain ⟨c,hc,h⟩ := moving_square U
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with m hm
  intro s b hs e
  exact hm s (s*b) hs (by rw [e]; ring)

/-- Variable exponents. Even exponents give a square straight away. For odd n
use s=y, since y * D = y^(n+1) is a square, before invoking fixed covers. -/
theorem no_perfect_powers {base α : ℝ} (hx : 1 < base) (hα : 0 < α) (U : UniformAt (w base α)) :
    ∀ᶠ m : ℕ in atTop, ∀ y : ℤ, ∀ n : ℕ, 2 ≤ n → number base α m ≠ y^n := by
  obtain ⟨c,hc,hmov⟩ := moving_square U
  obtain ⟨B,hB⟩ := exists_nat_gt ((Real.log (α+1) + Real.log base)/c)
  have hsmall : ∀ᶠ m : ℕ in atTop, ∀ n ∈ Finset.Icc 2 B,
      ∀ y : ℤ, number base α m ≠ y^n :=
    (eventually_all_finset _).mpr fun n hn => fixed_power U n (Finset.mem_Icc.mp hn).1
  filter_upwards [hmov,hsmall,fixed_power U 2 le_rfl,eventually_ge_atTop 1]
      with m h ht hsq hm
  intro y n hn e
  by_cases hnb : n ≤ B
  · exact ht n (Finset.mem_Icc.mpr ⟨hn,hnb⟩) y e
  have hy : y ≠ 0 := by
    intro hy
    exact hsq 0 (by rw [e,hy,zero_pow (show n ≠ 0 by omega),zero_pow (by decide : 2 ≠ 0)])
  obtain ⟨r,hr|hr⟩ := Nat.even_or_odd' n
  · exact hsq (y^r) (by rw [e,hr,mul_comm 2,pow_mul])
  have hl := h y (y^(r+1)) hy (by rw [e,hr]; ring)
  have habs : |(y:ℝ)|^n < (α+1)*base^m := by
    have ht : 0 ≤ number base α m := Int.floor_nonneg.mpr (by positivity)
    rw [← abs_pow,← Int.cast_pow,← e,abs_of_nonneg (by exact_mod_cast ht),add_mul,one_mul]
    exact (Int.floor_le _).trans_lt (lt_add_of_pos_right _ (by positivity))
  have hyp : 0 < |(y:ℝ)| := abs_pos.mpr (by exact_mod_cast hy)
  have hx' : 0 < base := by linarith
  have hu := Real.log_lt_log (pow_pos hyp n) habs
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow] at hu
  have hnb' : Real.log (α+1) + Real.log base < (n:ℝ)*c := by
    apply lt_trans ((div_lt_iff₀ hc).mp hB)
    exact mul_lt_mul_of_pos_right (by exact_mod_cast (show B < n by omega)) hc
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl2 := Real.log_nonneg (show (1:ℝ) ≤ α + 1 by linarith)
  linarith [mul_lt_mul_of_pos_left hl hn',mul_lt_mul_of_pos_right hnb'
    (show (0:ℝ) < m by linarith),mul_le_mul_of_nonneg_left hm' hl2]

end RPH.Digits
