module

public import RPH.SimplePrimeGap

@[expose] public section


/-! The archimedean size of a gap on residues with one free coordinate. -/
noncomputable section
open NumberField Filter RPH.Series RPH.Laurent RPH.Projection RPH.Moving
open RPH.GenericLaurent RPH.GenericGerms RPH.Weighted RPH.WeightedTranslation
open RPH.GenericLinear RPH.GenericWeights RPH.GenericBounds RPH.GenericObservations
open scoped Classical Topology

namespace RPH.SimplePrime
variable {k c p l : ℕ} {K : Type} [Field K] [NumberField K] {a : ℕ → Fin k → ℝ}
    (f : LocalFrame a K) (P : Split (f.W c) p l) (z : ℕ → Fin k → ℤ)
    {S : Finset (FinitePlace K)} (i : Fin l)

theorem observe_offset {w : Moving.Place S}
    (hw : absolute w = placeOf f (.inl (AlgEquiv.refl : K ≃ₐ[ℚ] K))) :
    emit K (fun n => (z (f.M*n+c) (P.pick i) : K) - f.center (f.M*n+c) (P.pick i)) =
      observe f (constantGerm K) P z id ((transform f K P w).symm (affineMon K f.s i)) := by
  let ψ := observe f (constantGerm K) P z id
  have hc (x : K) : ψ (algebraMap K _ x) = emit K (fun _ => x) := eval_constant _ _ _ _ _ _
  have ha : ψ (affineMon K f.s i) = emit K (fun n => (z (f.M*n+c) (P.pick i) : K)) :=
    eval_affine _ _ _ _ _ _
  have ht (u : Fin f.s → ℤ) : ψ (torusMon K l u) =
      emit K (fun n => f.value u ^ n) := eval_torus _ _ _ _ _ _
  change _ = ψ _
  rw [transform,translate_symm,translate_apply,forward_affine,chartAt_eq f P hw,
    map_add,ha,map_sum]
  simp only [Pi.neg_apply,Algebra.smul_def,map_mul,hc,ht]
  simp only [← map_mul,← map_sum,← map_add]
  apply congrArg (emit K)
  funext n
  simp only [Pi.add_apply,Finset.sum_apply,Pi.mul_apply,free_chart,LocalFrame.coeff,
    Function.comp_apply,Algebra.algebraMap_self_apply,
    neg_mul,Finset.sum_neg_distrib,← sub_eq_add_neg]
  congr 1
  refine f.incl.injective (show f.incl _ = f.incl _ from ?_)
  rw [f.lift_center,← f.lift c n,← Finset.sum_attach]
  congr 1
  exact Finset.sum_congr rfl fun u _ => mul_comm _ _

theorem theta_offset (w : Moving.Place S) :
    let F := (transform f K P w).symm (affineMon K f.s i)
    F ≠ 0 ∧ theta f P w F = 0 := by
  intro F
  have he : transform f K P w F = affineMon K f.s i := AlgEquiv.apply_symm_apply _ _
  have hn : F ≠ 0 := by
    intro hz
    rw [hz,map_zero] at he
    exact one_ne_zero (AddMonoidAlgebra.single_eq_zero.mp he.symm)
  refine ⟨hn,?_⟩
  obtain ⟨x,hle,ht⟩ := theta_leads f P hn w
  have h := hle.1
  rw [he,affineMon] at h
  simp at h
  rw [ht,h]
  exact map_zero (lambda f w)

theorem arch_offset (hpos : 0 < f.s)
    (he : Sublinear (fun n => f.M*n+c)
      (fun n => logErrorAt a (f.M*n+c) (z (f.M*n+c)))) :
    let d n := a (f.M*n+c) (P.pick i) - (z (f.M*n+c) (P.pick i) : ℝ)
    (∀ᶠ n in atTop, d n ≠ 0) ∧ Sublinear id (fun n => Real.log |d n|) := by
  intro d
  let y := fun n => (z (f.M*n+c) (P.pick i) : K) - f.center (f.M*n+c) (P.pick i)
  obtain ⟨T,had⟩ := admissible_exists f
  let w₀ := InfinitePlace.mk f.incl.toRingHom
  let w : Moving.Place T := .inl w₀
  have hw : absolute w = placeOf f (.inl (AlgEquiv.refl : K ≃ₐ[ℚ] K)) := rfl
  have hd (n) : absolute w (y n) = |d n| := by
    change ‖f.incl (y n)‖ = _
    simp only [y,map_sub,f.lift_center,map_intCast,d]
    rw [← Complex.ofReal_intCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
  let _ : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  obtain ⟨hg,hθ⟩ := theta_offset f P i w
  obtain ⟨hne,hlim⟩ := local_growth f P (constantGerm K) z (fun _ => rfl) strictMono_id he
    small_constant hpos had w _ hg y (observe_offset f P z i hw)
  constructor
  · filter_upwards [hne] with n hn
    have h := (absolute w).pos hn
    rwa [hd,abs_pos] at h
  rw [hθ] at hlim
  have h : Sublinear id (fun n => localLog w (y n)) := hlim
  have hw' : (weight w) ≠ 0 := by
    change (w₀.mult : ℝ) ≠ 0
    exact_mod_cast (InfinitePlace.mult_pos (w := w₀)).ne'
  have hf : (Module.finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  apply (h.const_mul ((Module.finrank ℚ K : ℝ) / weight w)).congr'
  filter_upwards with n
  rw [localLog,hd]
  field_simp

open Applications

theorem log_gap_bounds {x : ℝ} (hx : 1 < x) (m : ℕ) (hn : gap x m ≠ 0)
    (hd : x^m - (⌊x^m⌋ : ℝ) ≠ 0) :
    Real.log |x^m - (⌊x^m⌋ : ℝ)| - Real.log 2 ≤
      Real.log |(gap x m : ℝ)| - m * Real.log x ∧
    Real.log |(gap x m : ℝ)| - m * Real.log x ≤ Real.log 2 := by
  obtain ⟨hnn,hu⟩ := gap_bounds hx m
  have hg : 1 ≤ (gap x m : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ gap x m by omega)
  have hp : 0 < (gap x m : ℝ) := by linarith
  have hd' : 0 < x^m - (⌊x^m⌋ : ℝ) :=
    lt_of_le_of_ne (sub_nonneg.mpr (Int.floor_le _)) hd.symm
  rw [abs_of_pos hd',abs_of_pos hp]
  constructor
  · have ht : x^m * (x^m - (⌊x^m⌋ : ℝ)) ≤ (gap x m : ℝ) + 1 := by
      have hy := Int.lt_floor_add_one (x^(2*m))
      rw [mul_comm 2 m,pow_mul] at hy
      have hc : 0 ≤ (⌊x^m⌋ : ℝ) :=
        by exact_mod_cast Int.floor_nonneg.mpr (show 0 ≤ x^m by positivity)
      unfold gap
      rw [mul_comm 2 m,pow_mul]
      push_cast
      nlinarith [mul_nonneg hc hd'.le]
    have hz := Real.log_le_log (mul_pos (show 0 < x^m by positivity) hd')
      (show x^m * (x^m - (⌊x^m⌋ : ℝ)) ≤ 2 * (gap x m : ℝ) by linarith)
    rw [Real.log_mul (by positivity) hd'.ne',Real.log_pow,Real.log_mul (by norm_num) hp.ne'] at hz
    linarith
  · have hz := Real.log_le_log hp hu.le
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hz
    linarith

theorem gap_arch {x : ℝ} (hx : 1 < x) (g : Frame (consecutive x 2) K)
    (hpos : 0 < g.s) {c p l : ℕ} (_hc : c < g.M) (Q : Split (g.localFrame.W c) p l)
    (j : Fin l) (hj : Q.pick j = 0) (hne : ∀ᶠ n in atTop, gap x (g.M*n+c) ≠ 0) :
    Sublinear id (fun n => Real.log |(gap x (g.M*n+c) : ℝ)| - ((g.M*n+c:ℕ):ℝ)*Real.log x) := by
  have he : Sublinear (fun n => g.M*n+c) (fun n => logError (consecutive x 2)
      (g.M*n+c) (floorSeq (consecutive x 2) (g.M*n+c))) := by
    simp only [Sublinear,logError_floor,zero_div]
    exact tendsto_const_nhds
  have h := arch_offset g.localFrame Q (floorSeq (consecutive x 2)) j hpos he
  simp only [hj,consecutive,floorSeq,Fin.val_zero,zero_add,pow_one] at h
  obtain ⟨hn,hl⟩ := h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hl.add (sublinear_const strictMono_id (-Real.log 2)))
    (sublinear_const strictMono_id (Real.log 2)) ?_ ?_
  · filter_upwards [hne,hn] with n hg hd
    exact div_le_div_of_nonneg_right (log_gap_bounds hx _ hg hd).1 (Nat.cast_nonneg _)
  · filter_upwards [hne,hn] with n hg hd
    exact div_le_div_of_nonneg_right (log_gap_bounds hx _ hg hd).2 (Nat.cast_nonneg _)

end RPH.SimplePrime
