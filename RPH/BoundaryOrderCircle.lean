module

public import RPH.BoundaryOrderGaps

@[expose] public section


/-! Split a positive circular path at its leftmost point. -/
noncomputable section
open Set FundamentalGroup Real
open scoped unitInterval Classical
namespace RPH.Meridian.Boundary

def half : I := ⟨1/2,by constructor <;> norm_num⟩

theorem split {X : Type} [TopologicalSpace X] {C : Cover X} {x y o : X}
    (hx : C.Both x) (a : Path o x) (hy : C.Both y)
    (p : Path y y) (hz : C.Both (p half))
    (hu : ∀ t ≤ half, p t ∈ C.U true) (hl : ∀ t ≥ half, p t ∈ C.U false) :
    via (Cover.arm hx a true (hy true)) p (Cover.arm hx a true (hy true)) =
      Cover.cross hx a hy * (Cover.cross hx a hz)⁻¹ := by
  let q := (p.subpath 0 half).cast p.source.symm rfl
  let r := (p.subpath half 1).cast rfl p.target.symm
  have e : (q.trans r).Homotopic p := by
    have h := (Path.Homotopic.subpath_trans_subpath p 0 half 1).pathCast
      p.source.symm p.target.symm
    rw [Path.subpath_zero_one] at h
    exact h
  rw [← via_homotopic _ e]
  apply Cover.loop hx a hy hz q r
  · rw [show range q = p '' Set.Icc 0 half from Path.range_subpath_of_le _ _ _ (unitInterval.nonneg _)]
    exact image_subset_iff.mpr fun t ht => hu t ht.2
  · rw [show range r = p '' Set.Icc half 1 from Path.range_subpath_of_le _ _ _ (unitInterval.le_one _)]
    exact image_subset_iff.mpr fun t ht => hl t ht.1

def phase (t : I) : ℂ := Complex.exp ((t : ℝ) * (2 * π * Complex.I))

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]
@[simp] theorem phase_one : phase 1 = 1 := by simp [phase,Complex.exp_two_pi_mul_I]

@[simp] theorem phase_half : phase half = -1 := by
  unfold phase
  rw [show ((half : ℝ) : ℂ) * (2 * π * Complex.I) = π * Complex.I by
    simp [half]; ring]
  exact Complex.exp_pi_mul_I

@[simp] theorem norm_phase (t : I) : ‖phase t‖ = 1 := by
  simp [phase, Complex.norm_exp]

theorem upper {t : I} (ht : t ≤ half) : 0 ≤ (phase t).im := by
  change (t : ℝ) ≤ 1/2 at ht
  simp only [phase, Complex.exp_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, mul_zero, mul_one, sub_zero, add_zero, Real.exp_zero, one_mul]
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · exact mul_nonneg t.property.1 (by positivity)
  · nlinarith [Real.pi_pos]

theorem lower {t : I} (ht : half ≤ t) : (phase t).im ≤ 0 := by
  change (1:ℝ)/2 ≤ (t : ℝ) at ht
  simp only [phase, Complex.exp_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, mul_zero, mul_one, sub_zero, add_zero, Real.exp_zero, one_mul]
  rw [← Real.sin_sub_two_pi]
  apply Real.sin_nonpos_of_nonpos_of_neg_pi_le
  · nlinarith [Real.pi_pos,t.property.2]
  · nlinarith [Real.pi_pos]

variable {V : Finset ℂ} {v : ↥V} {x o : Base V}

namespace Axis
variable (A : Axis V)

/-- A neighbourhood in which no other puncture's ray can occur. -/
def zone (v : ↥V) : Set ℂ :=
  ⋂ w : ↥V, if w = v then univ else
    if A.X w.val < A.X v.val then {z | A.X w.val < A.X z} else {z | A.X z < A.X w.val}

theorem zone_open (v : ↥V) : IsOpen (A.zone v) := by
  apply isOpen_iInter_of_finite
  intro w
  split
  · exact isOpen_univ
  split
  · exact isOpen_lt continuous_const A.X.continuous
  · exact isOpen_lt A.X.continuous continuous_const

theorem zone_self (v : ↥V) : v.val ∈ A.zone v := by
  refine mem_iInter.mpr fun w => ?_
  split
  · exact trivial
  next e =>
    split
    · assumption
    next h => exact lt_of_le_of_ne (not_lt.mp h) fun hh => e (A.injective hh.symm)

theorem zone_other {z : ℂ} (hz : z ∈ A.zone v) {w : ↥V} (h : w ≠ v) :
    A.X z ≠ A.X w.val ∧ (A.X w.val < A.X z ↔ A.X w.val < A.X v.val) := by
  have hw := mem_iInter.mp hz w
  rw [ite_eq_right h] at hw
  split at hw
  next h' => exact ⟨ne_of_gt hw,iff_of_true hw h'⟩
  next h' => exact ⟨ne_of_lt hw,iff_of_false (not_lt.mpr (le_of_lt hw)) h'⟩

theorem zone_unique (z : ℂ) (hz : z ∈ A.zone v) (hm : z ∈ V) : z = v.val := by
  by_contra h
  exact (A.zone_other hz (w := ⟨z,hm⟩) (fun e => h (congrArg Subtype.val e))).1 rfl

theorem zone_both {z : Base V} (hz : z.val ∈ A.zone v) (hn : A.X z.val ≠ A.X v.val) :
    A.cover.Both z := by
  rw [A.gap]
  intro w
  by_cases h : w = v
  · exact h.symm ▸ hn
  · exact (A.zone_other hz h).1

theorem zone_side {z : Base V} (hz : z.val ∈ A.zone v) (i : Bool)
    (hi : Y i v.val ≤ Y i z.val) : z ∈ A.cover.U i := by
  intro w hw
  have e : w = v := by_contra fun h => (A.zone_other hz h).1 hw
  subst w
  refine lt_of_le_of_ne hi fun h => z.property ((A.ext hw ?_).symm ▸ v.property)
  cases i <;> simp_all only [Y_true,Y_false,neg_inj]

theorem zone_left {z : Base V} (hz : z.val ∈ A.zone v) (h : A.X z.val < A.X v.val) :
    A.left z.val = A.left v.val := by
  ext w
  rw [mem_left,mem_left]
  by_cases e : w = v
  · subst w; simp [not_lt.mpr h.le]
  · exact (A.zone_other hz e).2

theorem zone_right {z : Base V} (hz : z.val ∈ A.zone v) (h : A.X v.val < A.X z.val) :
    A.left z.val = A.through v := by
  ext w
  rw [mem_left,through,Finset.mem_insert,mem_left]
  by_cases e : w = v
  · subst w; simp [h]
  · rw [or_iff_right e]
    exact (A.zone_other hz e).2

theorem circle_zone (R : Radius v) (hs : Metric.closedBall v.val R.r ⊆ A.zone v) (t : I) :
    (R.circle t).val ∈ A.zone v := by
  apply hs
  rw [Metric.mem_closedBall,dist_eq_norm,R.circle_apply,add_sub_cancel_left,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos R.pos]
  change R.r * ‖phase t‖ ≤ R.r
  simp

theorem circle_right (R : Radius v) : A.X v.val < A.X R.start.val := by
  rw [R.start_val]
  simp [X_apply]
  linarith [R.pos]

theorem circle_left (R : Radius v) : A.X (R.circle half).val < A.X v.val := by
  rw [R.circle_apply]
  change A.X (v.val + R.r * phase half) < _
  simp [X_apply]
  linarith [R.pos]

theorem circle_upper (R : Radius v) {t : I} (ht : t ≤ half) :
    Y true v.val ≤ Y true (R.circle t).val := by
  rw [Y_true,Y_true,R.circle_apply]
  change v.val.im ≤ (v.val + R.r * phase t).im
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    add_zero]
  exact le_add_of_nonneg_right (mul_nonneg R.pos.le (upper ht))

theorem circle_lower (R : Radius v) {t : I} (ht : half ≤ t) :
    Y false v.val ≤ Y false (R.circle t).val := by
  rw [Y_false,Y_false,neg_le_neg_iff,R.circle_apply]
  change (v.val + R.r * phase t).im ≤ v.val.im
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    add_zero]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos R.pos.le (lower ht))


theorem small_class (hx : A.cover.Both x) (a : Path o x)
    (F : Finset ↥V → FundamentalGroup (Base V) o)
    (hF : ∀ (y : Base V) (hy : A.cover.Both y), F (A.left y.val) = Cover.cross hx a hy)
    (d : ℝ) (hd : 0 < d) (v : ↥V) :
    ∃ b : Based o v, b.radius.r < d ∧ b.cls = F (A.through v) * (F (A.left v.val))⁻¹ := by
  obtain ⟨R,hR,hsub⟩ := small_ball (δ := fun _ => d) (A.zone_open v) (A.zone_self v)
    hd (A.zone_unique (v := v))
  have hz : R.start.val ∈ A.zone v := R.start_mem hsub
  have hr := A.zone_both (z := R.start) hz (A.circle_right R).ne'
  have hl := A.zone_both (z := R.circle half) (A.circle_zone R hsub half) (A.circle_left R).ne
  let b : Based o v := ⟨R,Cover.arm hx a true (hr true)⟩
  refine ⟨b,hR,?_⟩
  have h := split hx a hr R.circle hl
    (fun t ht => A.zone_side (z := R.circle t) (A.circle_zone R hsub t) true (circle_upper R ht))
    (fun t ht => A.zone_side (z := R.circle t) (A.circle_zone R hsub t) false (circle_lower R ht))
  rw [← hF _ hr, ← hF _ hl, A.zone_right (z := R.start) hz (A.circle_right R),
    A.zone_left (z := R.circle half) (A.circle_zone R hsub half) (A.circle_left R)] at h
  exact h

end Axis
end RPH.Meridian.Boundary
