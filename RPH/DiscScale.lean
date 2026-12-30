module

public import RPH.DiscPolynomial
public import Mathlib.Topology.Algebra.MvPolynomial

@[expose] public section


/-! Weighted homogeneity and growth under bounded coefficient errors. -/

noncomputable section
open MvPolynomial Finset RPH.Groups Filter Topology
open scoped Classical
namespace RPH.Disc
variable {d : ℕ} {R : Type} [CommRing R]

theorem vand_scaling (q : R) (x : Fin d → R) :
    vand (fun i => q*x i)^2 = q^(d*(d-1)) * vand x^2 := by
  have he : Matrix.vandermonde (fun i => q*x i) =
      Matrix.of (fun i j => q^(j:Fin d).val * Matrix.vandermonde x i j) := by
    ext i j
    simp [Matrix.vandermonde_apply,mul_pow]
  unfold vand
  rw [he,Matrix.det_mul_row,mul_pow,prod_pow_eq_pow_sum,← pow_mul,
    Fin.sum_univ_eq_sum_range (fun i => i) d,sum_range_id,
    Nat.div_mul_cancel (Nat.even_mul_pred_self d).two_dvd]

theorem elem_scaling (q : R) (x : Fin d → R) (i : Fin d) :
    Coefficient.first d (fun j => q*x j) i =
      q^(i.val+1) * Coefficient.first d x i := by
  unfold Coefficient.first Coefficient.elem
  rw [mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [prod_mul_distrib,prod_const,(mem_powersetCard.mp hs).2]

theorem poly_scaling (hd : 0 < d) (q : ℂ) (v : Fin d → ℂ) :
    eval (fun i => q^(i.val+1) * v i) (map (algebraMap ℤ ℂ) (poly d)) =
      q^(d*(d-1)) * eval v (map (algebraMap ℤ ℂ) (poly d)) := by
  obtain ⟨hm,he⟩ := Joint.shape hd v
  have hs := IsAlgClosed.splits (monicFamily v)
  obtain ⟨w,hw⟩ := Joint.enum_roots _ (hs.natDegree_eq_card_roots.symm.trans he)
  have hw' : monicFamily v = ∏ i, (Polynomial.X + Polynomial.C ((-w) i)) := by
    simpa [sub_eq_add_neg] using (hs.eq_prod_roots_of_monic hm).trans hw.symm
  have hv := Coefficient.coeff_eq (Fintype.card_fin d) (-w) v hw'
  rw [← hv,← funext (elem_scaling q (-w)),poly_eval,poly_eval,vand_scaling]

theorem real_scaling (hd : 0 < d) (q : ℝ) (v : Fin d → ℤ) :
    eval (fun i => (v i : ℝ) / q^(i.val+1)) (map (algebraMap ℤ ℝ) (poly d)) =
      (disc v : ℝ) / q^(d*(d-1)) := by
  apply Complex.ofReal_injective
  have he := poly_scaling hd (q : ℂ)⁻¹ (fun i => (v i : ℂ))
  have hcast : (disc v : ℂ) =
      eval (fun i => (v i : ℂ)) (map (algebraMap ℤ ℂ) (poly d)) :=
    map_eval (algebraMap ℤ ℂ) v (poly d)
  rw [Complex.ofReal_div,Complex.ofReal_intCast,Complex.ofReal_pow,hcast]
  change Complex.ofRealHom (eval _ _) = _
  rw [map_eval,MvPolynomial.map_map]
  have hf : Complex.ofRealHom.comp (algebraMap ℤ ℝ) = algebraMap ℤ ℂ :=
    Subsingleton.elim _ _
  rw [hf]
  simpa only [Function.comp_def,show ∀ r, Complex.ofRealHom r = (r:ℂ) from fun _ => rfl,
    Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_intCast,div_eq_mul_inv,inv_pow,mul_comm] using he

/-- Integer coefficients approximating the dilation of the limiting monic polynomial. -/
def Rounded (x : ℝ) (c : Fin d → ℤ) (v : ℕ → Fin d → ℤ) : Prop :=
  ∃ C : ℝ, ∀ m i, |(v m i:ℝ) - (c i:ℝ)*(x^m)^(i.val+1)| ≤ C

variable {x : ℝ} {c : Fin d → ℤ} {v : ℕ → Fin d → ℤ}

theorem normalized (hx : 1 < x) (hv : Rounded x c v) :
    Tendsto (fun m i => (v m i:ℝ)/(x^m)^(i.val+1)) atTop (𝓝 fun i => (c i:ℝ)) := by
  obtain ⟨C,hC⟩ := hv
  apply tendsto_pi_nhds.mpr
  intro i
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (one_lt_pow₀ hx (Nat.succ_ne_zero i.val))).inv_tendsto_atTop
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ (show Tendsto (fun m : ℕ => C / (x^(i.val+1))^m)
    atTop (𝓝 0) by simpa only [div_eq_mul_inv,mul_zero,Pi.inv_apply,Nat.succ_eq_add_one] using ht.const_mul C)
  intro m
  have hp : 0 < (x^m)^(i.val+1) := by positivity
  rw [Real.norm_eq_abs,div_sub' hp.ne',abs_div,abs_of_pos hp,mul_comm _ (c i:ℝ),
    ← pow_mul,← pow_mul,mul_comm (i.val+1) m,pow_mul]
  exact div_le_div_of_nonneg_right (hC m i) hp.le

theorem normalized_disc (hd : 0 < d) (hx : 1 < x) (hv : Rounded x c v) :
    Tendsto (fun m => (disc (v m) : ℝ) / (x^m)^(d*(d-1))) atTop (𝓝 (disc c : ℝ)) := by
  have h := (continuous_eval (map (algebraMap ℤ ℝ) (poly d))).continuousAt.tendsto.comp
    (normalized hx hv)
  have e : (disc c : ℝ) = eval (fun i => (c i:ℝ)) (map (algebraMap ℤ ℝ) (poly d)) :=
    map_eval (algebraMap ℤ ℝ) c (poly d)
  rw [e]
  simpa only [Function.comp_def,real_scaling hd] using h

theorem disc_growth (hd : 0 < d) (hx : 1 < x) (hv : Rounded x c v) (hc : disc c ≠ 0) :
    (∀ᶠ m in atTop, disc (v m) ≠ 0) ∧
      Tendsto (fun m => Real.log |(disc (v m) : ℝ)| / m) atTop
        (𝓝 ((d*(d-1):ℕ) * Real.log x)) := by
  have he := normalized_disc hd hx hv
  have h0 : (disc c : ℝ) ≠ 0 := by exact_mod_cast hc
  have hn : ∀ᶠ m in atTop, disc (v m) ≠ 0 := by
    filter_upwards [he.eventually (isOpen_ne.mem_nhds h0)] with m hm
    intro h
    exact hm (by simp [h])
  refine ⟨hn,?_⟩
  have hl := (he.log h0).div_atTop tendsto_natCast_atTop_atTop
  have hi := hl.add (tendsto_const_nhds (x := ((d*(d-1):ℕ) * Real.log x)))
  rw [zero_add] at hi
  apply hi.congr'
  filter_upwards [hn,eventually_gt_atTop 0] with m hm hp
  have hmp : (m : ℝ) ≠ 0 := by positivity
  rw [Real.log_div (by exact_mod_cast hm) (by positivity),Real.log_pow,Real.log_pow,
    Real.log_abs]
  field_simp
  ring

end RPH.Disc
