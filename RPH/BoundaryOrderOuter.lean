module

public import RPH.BoundaryOrderCircle

@[expose] public section


/-! A circle enclosing the punctures and its orientation in the coordinate at infinity. -/
noncomputable section
open Set FundamentalGroup Real
open scoped unitInterval Classical
namespace RPH.Meridian.Boundary
variable {V : Finset ℂ} {o : Base V}

structure Outer (V : Finset ℂ) where
  r : ℝ
  pos : 0 < r
  encloses : ∀ v : ↥V, ‖v.val‖ < r

namespace Outer
variable (B : Outer V)

theorem avoid {z : ℂ} (e : ‖z‖ = B.r) : z ∉ V :=
  fun h => (B.encloses ⟨z,h⟩).ne e

def start : Base V := ⟨B.r,B.avoid (by simp [abs_of_pos B.pos])⟩

def circle : Path B.start B.start where
  toFun t := ⟨B.r * phase t,B.avoid (by simp [abs_of_pos B.pos])⟩
  continuous_toFun := by unfold phase; fun_prop
  source' := by apply Subtype.ext; simp [start]
  target' := by apply Subtype.ext; simp [start]

theorem circle_apply (t : I) : (B.circle t).val =
    B.r * Complex.exp ((t : ℝ) * (2 * π * Complex.I)) := rfl

theorem circle_norm (t : I) : ‖(B.circle t).val‖ = B.r := by
  change ‖(B.r : ℂ) * phase t‖ = _
  simp [abs_of_pos B.pos]

def infinity : Path B.start B.start := B.circle.symm

theorem infinity_apply (t : I) : (B.infinity t).val =
    B.r * Complex.exp (-((t : ℝ) * (2 * π * Complex.I))) := by
  rw [infinity,Path.symm_apply,Function.comp_apply,circle_apply,unitInterval.coe_symm_eq,
    Complex.ofReal_sub,Complex.ofReal_one,sub_mul,one_mul,sub_eq_add_neg,Complex.exp_add,
    Complex.exp_two_pi_mul_I,one_mul]

theorem local_coordinate (t : I) : (B.infinity t).val⁻¹ =
    ((B.r⁻¹ : ℝ) : ℂ) * Complex.exp ((t : ℝ) * (2 * π * Complex.I)) := by
  rw [infinity_apply,Complex.exp_neg,mul_inv,inv_inv,Complex.ofReal_inv]

end Outer

namespace Axis
variable (A : Axis V)

/-- On the vertical segment between a puncture and the horizontal axis, the
norm is bounded in terms of the puncture and the shear. -/
def bound (z : ℂ) : ℝ := |A.X z| + |A.k| * |z.im| + |z.im|

theorem abs_le_bound (z : ℂ) : |A.X z| ≤ A.bound z :=
  (le_add_of_nonneg_right (mul_nonneg (abs_nonneg A.k) (abs_nonneg z.im))).trans
    (le_add_of_nonneg_right (abs_nonneg z.im))

theorem norm_le_bound {z w : ℂ} (h : A.X z = A.X w) (hi : |z.im| ≤ |w.im|) :
    ‖z‖ ≤ A.bound w := by
  have he : z.re = A.X w - A.k * z.im := by rw [← h,X_apply,add_sub_cancel_right]
  apply (Complex.norm_le_abs_re_add_abs_im z).trans
  apply add_le_add _ hi
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hi (abs_nonneg _))

theorem large (δ : ↥V → ℝ) (D : ℝ) :
    ∃ B : Outer V, D < B.r ∧ (∀ v : ↥V, ‖v.val‖ + δ v < B.r) ∧
      ∀ v : ↥V, A.bound v.val < B.r := by
  let f (v : ↥V) := max (‖v.val‖ + δ v) (A.bound v.val)
  obtain ⟨u,hu⟩ := (Set.finite_range f).bddAbove
  obtain ⟨r,hr⟩ := exists_gt (max 0 (max D u))
  have h (v : ↥V) : f v < r :=
    lt_of_le_of_lt (hu (mem_range_self v)) (max_lt_iff.mp (max_lt_iff.mp hr).2).2
  have hb (v : ↥V) : A.bound v.val < r := (le_max_right _ _).trans_lt (h v)
  have he (v : ↥V) : ‖v.val‖ < r := lt_of_le_of_lt (A.norm_le_bound rfl le_rfl) (hb v)
  exact ⟨⟨r,(max_lt_iff.mp hr).1,he⟩,(max_lt_iff.mp (max_lt_iff.mp hr).2).1,
    fun v => (le_max_left _ _).trans_lt (h v),hb⟩

variable {B : Outer V} (hb : ∀ v : ↥V, A.bound v.val < B.r)
include hb

theorem outer_side {z : Base V} (h : ‖z.val‖ = B.r) (i : Bool) (hi : 0 ≤ Y i z.val) :
    z ∈ A.cover.U i := by
  intro v hv
  by_contra! hle
  have hl : |z.val.im| ≤ |v.val.im| := by
    cases i
    · simp only [Y_false] at hi hle
      rw [abs_of_nonpos (neg_nonneg.mp hi)]
      exact hle.trans (neg_le_abs _)
    · simp only [Y_true] at hi hle
      rw [abs_of_nonneg hi]
      exact hle.trans (le_abs_self _)
  exact (not_le_of_gt (hb v)) (h ▸ A.norm_le_bound hv hl)

theorem outer_right (v : ↥V) : A.X v.val < A.X B.start.val := by
  have h := (A.abs_le_bound _).trans_lt (hb v)
  change A.X v.val < A.X (B.r : ℂ)
  rw [show A.X (B.r : ℂ) = B.r from by simp [X_apply]]
  exact (le_abs_self _).trans_lt h

theorem outer_left (v : ↥V) : A.X (B.circle half).val < A.X v.val := by
  have h := (A.abs_le_bound _).trans_lt (hb v)
  change A.X ((B.r : ℂ) * phase half) < _
  rw [phase_half,mul_neg_one,map_neg,show A.X (B.r : ℂ) = B.r from by simp [X_apply]]
  exact (abs_lt.mp h).1

theorem outer_start : A.cover.Both B.start :=
  (A.gap _).mpr fun v => (A.outer_right hb v).ne'

theorem outer_full : A.left B.start.val = Finset.univ := by
  ext v
  simp [A.outer_right hb v]

theorem outer_empty : A.left (B.circle half).val = ∅ := by
  ext v
  simp [not_lt.mpr (A.outer_left hb v).le]

theorem outer_class (a : Path o B.start) (F : Finset ↥V → FundamentalGroup (Base V) o)
    (hF : ∀ (y : Base V) (hy : A.cover.Both y), F (A.left y.val) =
      Cover.cross (A.outer_start hb) a hy) :
    ∃ b : Path o B.start, via b B.circle b = F Finset.univ * (F ∅)⁻¹ := by
  have hx := A.outer_start hb
  have hz := (A.gap (B.circle half)).mpr fun v => (A.outer_left hb v).ne
  refine ⟨Cover.arm hx a true (hx true),?_⟩
  have hu (t : I) (ht : t ≤ half) : B.circle t ∈ A.cover.U true := by
    apply A.outer_side hb (B.circle_norm t)
    rw [Y_true]
    change 0 ≤ ((B.r : ℂ) * phase t).im
    simpa using mul_nonneg B.pos.le (upper ht)
  have hl (t : I) (ht : half ≤ t) : B.circle t ∈ A.cover.U false := by
    apply A.outer_side hb (B.circle_norm t)
    rw [Y_false,neg_nonneg]
    change ((B.r : ℂ) * phase t).im ≤ 0
    simpa using mul_nonpos_of_nonneg_of_nonpos B.pos.le (lower ht)
  rw [split hx a hx B.circle hz hu hl, ← hF _ hx, ← hF _ hz, A.outer_full hb, A.outer_empty hb]

end Axis
end RPH.Meridian.Boundary
