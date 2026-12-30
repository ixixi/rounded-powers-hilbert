module

public import RPH.Avoid
public import RPH.Examples
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.RingTheory.Prime
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Tactic.FinCases

@[expose] public section


/-! Specializations at two consecutive powers and exact exceptional subsequences. -/
noncomputable section
open Polynomial Filter
namespace RPH.Applications

variable {k : ℕ}

/-- Eisenstein for a prime multivariate polynomial, then passage to the
rational function field. -/
theorem binomial_irreducible {p : Params k ℚ} (hp : Prime p) {n : ℕ} (hn : 0 < n) :
    Irreducible (generic (X^n - C p)) := by
  have hm := monic_X_pow_sub_C p hn.ne'
  have hi := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have he : IsEisensteinAt (X^n - C p) (Ideal.span {p}) := by
    constructor
    · rw [hm.leadingCoeff]
      exact hi.one_notMem
    · intro i ih
      rw [natDegree_X_pow_sub_C] at ih
      rw [coeff_sub,coeff_X_pow,ite_eq_right ih.ne,coeff_C,Ideal.mem_span_singleton]
      split <;> simp
    · rw [coeff_sub,coeff_X_pow,ite_eq_right hn.ne,coeff_C_zero,zero_sub,
        Ideal.span_singleton_pow,Ideal.mem_span_singleton,dvd_neg,sq]
      rintro ⟨t,ht⟩
      have e : p * 1 = p * (p*t) := by rw [mul_one,← mul_assoc]; exact ht
      exact hp.not_isUnit (isUnit_of_dvd_one ⟨t,mul_left_cancel₀ hp.ne_zero e⟩)
  apply (hm.irreducible_iff_irreducible_map_fraction_map (K := Functions k ℚ)).mp
  exact he.irreducible hi hm.isPrimitive (by rw [natDegree_X_pow_sub_C]; exact hn)

/-- The second coordinate can be translated by a polynomial in the first. -/
theorem shear_prime (u : Fin k) (p : Params k ℚ)
    (fix : ∀ f : Params k ℚ →ₐ[ℚ] Params k ℚ,
      (∀ v, v ≠ u → f (MvPolynomial.X v) = MvPolynomial.X v) → f p = p) :
    Prime ((MvPolynomial.X u : Params k ℚ) - p) := by
  let f : Params k ℚ →ₐ[ℚ] Params k ℚ :=
    MvPolynomial.aeval fun i => if i = u then MvPolynomial.X i - p else MvPolynomial.X i
  let g : Params k ℚ →ₐ[ℚ] Params k ℚ :=
    MvPolynomial.aeval fun i => if i = u then MvPolynomial.X i + p else MvPolynomial.X i
  have fp : f p = p := fix f (by intro v hv; simp [f,hv])
  have gp : g p = p := fix g (by intro v hv; simp [g,hv])
  have fx (i : Fin k) : f (MvPolynomial.X i) =
      if i = u then MvPolynomial.X i - p else MvPolynomial.X i := MvPolynomial.aeval_X _ _
  have gx (i : Fin k) : g (MvPolynomial.X i) =
      if i = u then MvPolynomial.X i + p else MvPolynomial.X i := MvPolynomial.aeval_X _ _
  have hi : f.comp g = AlgHom.id ℚ (Params k ℚ) := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases e : i = u <;> simp [gx,fx,e,fp]
  have hj : g.comp f = AlgHom.id ℚ (Params k ℚ) := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases e : i = u <;> simp [gx,fx,e,gp]
  let e := AlgEquiv.ofAlgHom f g hi hj
  have h : Prime (e (MvPolynomial.X u)) :=
    (MulEquiv.prime_iff e).mpr MvPolynomial.X_prime
  change Prime (f (MvPolynomial.X u)) at h
  simpa [fx] using h

def delta : Params 2 ℚ := MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2

theorem delta_prime : Prime delta := by
  exact shear_prime 1 _ (fun f hf => by rw [map_pow,hf 0 (by decide)])

def gapFamily (n : ℕ) (s : ℤ) : Family 2 ℚ :=
  X^n - C (MvPolynomial.C (s : ℚ) * delta)

theorem gap_irreducible {n : ℕ} (hn : 0 < n) {s : ℤ} (hs : s ≠ 0) :
    Irreducible (generic (gapFamily n s)) :=
  binomial_irreducible (prime_mul_iff.mpr (.inr
    ⟨(isUnit_iff_ne_zero.mpr (show (s : ℚ) ≠ 0 by exact_mod_cast hs)).map
      MvPolynomial.C,delta_prime⟩)) hn

@[simp] theorem gap_degree (n : ℕ) (s : ℤ) : (gapFamily n s).natDegree = n :=
  natDegree_X_pow_sub_C

theorem gap_totalDegree (n : ℕ) (s : ℤ) (hn : 2 ≤ n) :
    totalDegree (gapFamily n s) ≤ n := by
  apply Finset.sup_le
  intro i hi
  have hi' := mem_support_iff.mp hi
  have c : (gapFamily n s).coeff i =
      (if i = n then 1 else 0) - (if i = 0 then MvPolynomial.C (s : ℚ) * delta else 0) := by
    rw [gapFamily,coeff_sub,coeff_X_pow,coeff_C]
  rw [c] at hi' ⊢
  by_cases eq : i = 0
  · subst i
    simp only [ite_eq_right (show 0 ≠ n by omega), ite_true,zero_sub,
      MvPolynomial.totalDegree_neg,zero_add]
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine le_trans (MvPolynomial.totalDegree_sub _ _) ?_
    simp [MvPolynomial.totalDegree_X_pow,hn]
  · by_cases e : i = n
    · simp [e,show n ≠ 0 by omega]
    · simp [eq,e] at hi'

/-- Height bound for a primitive integral tuple having a designated unit entry. -/
theorem sparse_height {ι : Type} [Fintype ι] (x : ι → ℚ) (i : ι) (hi : x i = 1)
    (s : ℤ) (hs : s ≠ 0)
    (hc : ∀ j, x j = 0 ∨ x j = 1 ∨ x j = s ∨ x j = -(s:ℚ)) :
    Height.logHeight x ≤ Real.log |(s:ℝ)| := by
  have hc' : ∀ j, ∃ z : ℤ, (z : ℚ) = x j ∧ |z| ≤ |s| := by
    intro j
    rcases hc j with e | e | e | e
    · exact ⟨0,by simp [e]⟩
    · exact ⟨1,by simp [e]; exact Int.add_one_le_of_lt (abs_pos.mpr hs)⟩
    · exact ⟨s,by simp [e]⟩
    · exact ⟨-s,by simp [e]⟩
  choose z hz hb using hc'
  have hzi : z i = 1 := by exact_mod_cast (hz i).trans hi
  have hg : Finset.univ.gcd z = 1 := by
    rw [← Finset.normalize_gcd, normalize_eq_one]
    exact isUnit_of_dvd_one (hzi ▸ Finset.gcd_dvd (f := z) (Finset.mem_univ i))
  let : Nonempty ι := ⟨i⟩
  have eq : x = (Int.cast : ℤ → ℚ) ∘ z := funext fun j => (hz j).symm
  rw [eq, Rat.logHeight_eq_max_abs_of_gcd_eq_one hg]
  have h₁ : (1 : ℤ) ≤ ⨆ j, |z j| := Finite.le_ciSup_of_le i (by simp [hzi])
  refine Real.log_le_log (by exact_mod_cast (show (0 : ℤ) < ⨆ j, |z j| by omega)) ?_
  exact_mod_cast (show (⨆ j, |z j|) ≤ |s| from ciSup_le hb)

theorem gap_height {n : ℕ} (hn : 0 < n) {s : ℤ} (hs : s ≠ 0) :
    polyHeight (gapFamily n s) ≤ Real.log |(s:ℝ)| := by
  classical
  have lead : (gapFamily n s).coeff n = 1 := by
    rw [gapFamily,coeff_sub,coeff_X_pow,coeff_C,ite_eq_right hn.ne',ite_eq_left rfl,sub_zero]
  have imem : Sigma.mk n (0 : Fin 2 →₀ ℕ) ∈ coeffIndex (gapFamily n s) := by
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
    simp only [coeffTuple,gapFamily,coeff_sub,coeff_X_pow,ite_eq_right e,coeff_C_zero,
      zero_sub,MvPolynomial.coeff_neg,MvPolynomial.coeff_C_mul,delta,
      MvPolynomial.coeff_sub,MvPolynomial.coeff_X,MvPolynomial.coeff_X_pow]
    split_ifs <;> simp
  simp only [coeffTuple,gapFamily,coeff_sub,coeff_X_pow,coeff_C,ite_eq_right e,ite_eq_right z]
  simp

def gap (x : ℝ) (m : ℕ) : ℤ := ⌊x ^ (2*m)⌋ - ⌊x ^ m⌋ ^ 2

theorem gap_bounds {x : ℝ} (hx : 1 < x) (m : ℕ) :
    0 ≤ gap x m ∧ (gap x m : ℝ) < 2*x^m := by
  have nq : 0 ≤ x^m := by positivity
  have h₀ := Int.floor_nonneg.mpr nq
  have h₁ := Int.floor_le (x^m)
  have h₂ := Int.lt_floor_add_one (x^m)
  have h₃ := Int.floor_le (x^(2*m))
  have hx0 : (0:ℝ) ≤ ⌊x^m⌋ := by exact_mod_cast h₀
  unfold gap
  constructor
  · rw [sub_nonneg, Int.le_floor, Int.cast_pow, mul_comm 2 m, pow_mul]
    exact pow_le_pow_left₀ hx0 h₁ _
  · push_cast
    rw [mul_comm 2 m,pow_mul] at h₃ ⊢
    nlinarith [mul_pos (sub_pos.mpr h₂) (show 0 < x^m + ⌊x^m⌋ by positivity)]

theorem delta_eval (x : ℝ) (m : ℕ) :
    MvPolynomial.eval (fun i => (floorSeq (consecutive x 2) m i : ℚ)) delta =
      (gap x m : ℚ) := by
  simp [delta, floorSeq_consecutive, gap]

theorem gap_root {x : ℝ} {m n : ℕ} {s y : ℤ}
    (eq : y^n = s * gap x m) :
    (specialize (gapFamily n s) (floorSeq (consecutive x 2) m)).IsRoot (y:ℚ) := by
  rw [IsRoot.def,specialize,gapFamily,Polynomial.map_sub,Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_C,map_mul,MvPolynomial.eval_C,delta_eval]
  simp only [eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero]
  exact_mod_cast eq

/-- The coefficient s may move with time. This also bounds the squarefree
part, as s*D is a square whenever D=s*b². -/
theorem moving_square {x : ℝ} (U : Uniform (consecutive x 2)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop,
       ∀ s b : ℤ, s ≠ 0 → b^2 = s * gap x m → c*m < Real.log |(s:ℝ)| := by
  obtain ⟨c,hc,hN⟩ := U.no_root_budget ℚ 2
  refine ⟨c,hc,?_⟩
  filter_upwards [hN] with m h
  intro s b hs hb
  by_contra! hlog
  exact h _ (gapFamily 2 s) (by simp) (gap_totalDegree 2 s le_rfl)
    (gap_irreducible (by decide) hs) (by rw [logError_floor,zero_add]
                                         exact (gap_height (by decide) hs).trans hlog)
    b (gap_root hb)

theorem fixed_power {x : ℝ} (U : Uniform (consecutive x 2)) (n : ℕ) (hn : 2 ≤ n) :
    ∀ᶠ m : ℕ in atTop, ∀ y : ℤ, gap x m ≠ y^n := by
  obtain ⟨c,hc,hN⟩ := U.no_root_budget ℚ n
  filter_upwards [hN] with m h
  intro y eq
  have cost : logError (consecutive x 2) m (floorSeq (consecutive x 2) m) +
      polyHeight (gapFamily n 1) ≤ c*m := by
    rw [logError_floor,zero_add]
    refine (gap_height (by omega) one_ne_zero).trans ?_
    simp
    positivity
  exact h _ (gapFamily n 1) (by simpa) (gap_totalDegree n 1 hn)
    (gap_irreducible (by omega) one_ne_zero) cost y (gap_root (by rw [one_mul,eq]))

/-- Exponential growth of the integer s in any representation D=s*b². -/
theorem squarepart_growth {x : ℝ} (U : Uniform (consecutive x 2)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop,
       ∀ s b : ℤ, s ≠ 0 → gap x m = s * b^2 → c*m < Real.log |(s:ℝ)| := by
  obtain ⟨c,hc,h⟩ := moving_square U
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with m hm
  intro s b hs e
  exact hm s (s*b) hs (by rw [e]; ring)

/-- Variable exponents. Even exponents give a square straight away. For odd n
use s=y, since y * D = y^(n+1) is a square, before invoking fixed covers. -/
theorem no_perfect_powers {x : ℝ} (hx : 1 < x) (U : Uniform (consecutive x 2)) :
    ∀ᶠ m : ℕ in atTop, ∀ y : ℤ, ∀ n : ℕ, 2 ≤ n → gap x m ≠ y^n := by
  obtain ⟨c,hc,hmov⟩ := moving_square U
  obtain ⟨B,hB⟩ := exists_nat_gt ((Real.log 2 + Real.log x)/c)
  have hsmall : ∀ᶠ m : ℕ in atTop, ∀ n ∈ Finset.Icc 2 B,
      ∀ y : ℤ, gap x m ≠ y^n :=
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
  have habs : |(y:ℝ)|^n < 2*x^m := by
    rw [← abs_pow,← Int.cast_pow,← e,abs_of_nonneg (by exact_mod_cast (gap_bounds hx m).1)]
    exact (gap_bounds hx m).2
  have hyp : 0 < |(y:ℝ)| := abs_pos.mpr (by exact_mod_cast hy)
  have hx' : 0 < x := by linarith
  have hu := Real.log_lt_log (pow_pos hyp n) habs
  rw [Real.log_pow,Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hu
  have hnb' : Real.log 2 + Real.log x < (n:ℝ)*c := by
    apply lt_trans ((div_lt_iff₀ hc).mp hB)
    exact mul_lt_mul_of_pos_right (by exact_mod_cast (show B < n by omega)) hc
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl2 := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  linarith [mul_lt_mul_of_pos_left hl hn',mul_lt_mul_of_pos_right hnb'
    (show (0:ℝ) < m by linarith),mul_le_mul_of_nonneg_left hm' hl2]

/-- A nonsquare value rules out a generic square. -/
theorem generic_quadratic (p : Params k ℚ) (a : Fin k → ℚ)
    (ha : ¬IsSquare (MvPolynomial.eval a p)) :
    Irreducible (generic (X^2 - C p)) := by
  have hm := monic_X_pow_sub_C p (by decide : 2 ≠ 0)
  apply (hm.irreducible_iff_irreducible_map_fraction_map (K := Functions k ℚ)).mp
  apply hm.irreducible_of_irreducible_map (MvPolynomial.eval a)
  rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C]
  exact X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb =>
    ha ⟨b, by rw [← hb, sq]⟩

theorem avoid_square {x : ℝ} (U : Uniform (consecutive x k))
    (p : Params k ℚ) (a : Fin k → ℚ) (ha : ¬IsSquare (MvPolynomial.eval a p)) :
    ∀ᶠ m : ℕ in atTop,
      ¬IsSquare (MvPolynomial.eval (fun i => (floorSeq (consecutive x k) m i : ℚ)) p) := by
  have hi := generic_quadratic p a ha
  have hd : 2 ≤ (X^2 - C p).natDegree := by rw [natDegree_X_pow_sub_C]
  obtain ⟨c,hc,hN⟩ := U.fixed (X^2 - C p) (by omega) hi.separable
  filter_upwards [hN] with m hm
  rintro ⟨t,ht⟩
  have h := hm (floorSeq (consecutive x k) m) (by rw [logError_floor]; positivity)
  apply h.no_root hi hd t
  rw [IsRoot.def,specialize,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,
    Polynomial.map_C,eval_sub,eval_pow,eval_X,eval_C,ht,sq,sub_self]

theorem lucas_identity (n : ℕ) :
    (2*(Nat.fib (n+1):ℚ) - Nat.fib n)^2 = 5*(Nat.fib n:ℚ)^2 + 4*(-1)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.fib_add_two, Nat.cast_add, pow_succ (-1)]
    linarith

theorem no_fibonacci {x : ℝ} (U : Uniform (consecutive x 2)) :
    ∀ᶠ m : ℕ in atTop, ∀ j : ℕ, gap x m ≠ (Nat.fib j:ℤ) := by
  have hp := avoid_square U (5*delta^2 + 4) ![0,4] (by norm_num [delta])
  have hn := avoid_square U (5*delta^2 - 4) ![0,4] (by norm_num [delta])
  filter_upwards [hp,hn] with m hp hn
  intro j he
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, delta_eval, he, Int.cast_natCast]
    at hp hn
  obtain ⟨r,e|e⟩ := Nat.even_or_odd' j
  · refine hp ⟨2*(Nat.fib (j+1):ℚ) - Nat.fib j,?_⟩
    rw [← sq,lucas_identity,e,pow_mul]
    norm_num
  · refine hn ⟨2*(Nat.fib (j+1):ℚ) - Nat.fib j,?_⟩
    rw [← sq,lucas_identity,e,pow_succ (-1),pow_mul]
    norm_num
    ring

theorem golden_not_uh :
    ¬ PolyUH ℚ (floorSeq (consecutive ((1+Real.sqrt 5)/2) 1)) := by
  intro h
  let p : Params 1 ℚ := MvPolynomial.X 0 + 3
  have hi := generic_quadratic p ![0] (by norm_num [p])
  have hd : 2 ≤ (X^2 - C p).natDegree := by rw [natDegree_X_pow_sub_C]
  obtain ⟨B,hB⟩ := (h _ (.cover _ hi hd)).bddAbove
  let n := B+1
  have hn : 0 < n := Nat.succ_pos _
  obtain ⟨a,ha⟩ := Examples.golden_obstruction n hn
  have hh : 4*n ≤ B := by
    apply hB
    refine ⟨(a:ℚ),?_⟩
    simp [IsRoot.def,specialize,p,floorSeq_consecutive]
    rw [sub_eq_zero]
    have hq := congrArg (Int.cast : ℤ → ℚ) ha.symm
    push_cast at hq
    exact hq
  unfold n at hh
  omega

theorem sqrt_three_not_uh :
    ¬ PolyUH ℚ (floorSeq (consecutive (1+Real.sqrt 3) 2)) := by
  intro h
  let p : Params 2 ℚ := 2*((MvPolynomial.X 0+1)^2 - (MvPolynomial.X 1+1))
  have hi := generic_quadratic p ![0,-1] (by norm_num [p])
  have hd : 2 ≤ (X^2 - C p).natDegree := by rw [natDegree_X_pow_sub_C]
  obtain ⟨B,hB⟩ := (h _ (.cover _ hi hd)).bddAbove
  let n := B+1
  have hn : 0 < n := Nat.succ_pos _
  have ha := Examples.sqrt_three_obstruction n hn
  have hh : 2*n ≤ B := by
    apply hB
    refine ⟨(2*2^n:ℚ),?_⟩
    simp [IsRoot.def,specialize,p,floorSeq_consecutive]
    rw [sub_eq_zero]
    norm_cast
    rw [ha]
    push_cast
    ring
  unfold n at hh
  omega

def valueFamily (g : Polynomial ℚ) : Family 2 ℚ :=
  g.map MvPolynomial.C - C delta

theorem value_degree (g : Polynomial ℚ) : (valueFamily g).natDegree = g.natDegree := by
  rw [valueFamily,natDegree_sub_C,natDegree_map_eq_of_injective (MvPolynomial.C_injective _ _)]

/-- Put the root variable and both base variables on the same footing. -/
theorem value_prime (g : Polynomial ℚ) : Prime (valueFamily g) := by
  let e := MvPolynomial.finSuccEquiv ℚ 2
  let u := (1 : Fin 2).succ
  let v := (0 : Fin 2).succ
  let p : Params 3 ℚ := aeval (MvPolynomial.X 0) g + MvPolynomial.X v ^ 2
  have hp : Prime (MvPolynomial.X u - p) := by
    apply shear_prime
    intro f hf
    unfold p
    rw [map_add, ← aeval_algHom_apply, hf 0 (by decide), map_pow, hf v (by decide)]
  have hm : Prime (e (-(MvPolynomial.X u - p))) := (MulEquiv.prime_iff e).mpr hp.neg
  have ex : e (MvPolynomial.X 0) = X := MvPolynomial.finSuccEquiv_X_zero
  have eu : e (MvPolynomial.X u) = C (MvPolynomial.X 1) := MvPolynomial.finSuccEquiv_X_succ
  have ev : e (MvPolynomial.X v) = C (MvPolynomial.X 0) := MvPolynomial.finSuccEquiv_X_succ
  have eg : e (aeval (MvPolynomial.X 0) g) = g.map MvPolynomial.C := by
    rw [← aeval_algHom_apply, ex, aeval_X_left_eq_map]
    rfl
  have he : e (-(MvPolynomial.X u - p)) = valueFamily g := by
    unfold p valueFamily delta
    rw [map_neg,map_sub,eu,map_add,eg,map_pow,ev,map_sub,map_pow]
    ring
  rwa [he] at hm

theorem value_irreducible (g : Polynomial ℚ) (hd : 2 ≤ g.natDegree) :
    Irreducible (generic (valueFamily g)) := by
  have hi := (value_prime g).irreducible
  have hprim := hi.isPrimitive (by rw [value_degree]; omega)
  exact (hprim.irreducible_iff_irreducible_map_fraction_map (K := Functions 2 ℚ)).mp hi

theorem no_polynomial_values {x : ℝ} (U : Uniform (consecutive x 2))
    (g : Polynomial ℚ) (hd : 2 ≤ g.natDegree) :
    ∀ᶠ m : ℕ in atTop, ∀ y : ℚ, (gap x m : ℚ) ≠ g.eval y := by
  have hi := value_irreducible g hd
  have he : 2 ≤ (valueFamily g).natDegree := by rwa [value_degree]
  obtain ⟨c,hc,hN⟩ := U.fixed (valueFamily g) (by omega) hi.separable
  filter_upwards [hN] with m hm
  intro y hy
  have h := hm (floorSeq (consecutive x 2) m) (by rw [logError_floor]; positivity)
  apply h.no_root hi he y
  rw [IsRoot.def,specialize,valueFamily,Polynomial.map_sub,Polynomial.map_map,Polynomial.map_C,delta_eval]
  have hc : (MvPolynomial.eval (fun i => (floorSeq (consecutive x 2) m i : ℚ))).comp MvPolynomial.C = RingHom.id ℚ := by
    apply RingHom.ext
    intro r
    simp
  simp [hc,hy]

end RPH.Applications
