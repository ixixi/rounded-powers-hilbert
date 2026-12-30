module

public import RPH.MeridianRegions
public import RPH.SplitLoops
public import Mathlib.Analysis.Normed.Module.Normalize

@[expose] public section


/-! Positive meridians in a punctured plane. Their radii may be prescribed
up to any positive upper bounds, before a choice of stems is made. -/
noncomputable section
open Set FundamentalGroup NormedSpace
open scoped unitInterval
namespace RPH.Meridian
open Splitting (Punctured unitPoint turn winding winding_turn)

variable {V : Finset ℂ} {v : ↥V} {o x : Base V} {S : Set ℂ}

structure Radius (v : ↥V) where
  r : ℝ
  pos : 0 < r
  sep : ∀ w ∈ V, w ≠ v.val → r < dist w v.val

namespace Radius
variable (R : Radius v)

theorem avoid {w : ℂ} (hw : dist w v.val = R.r) : w ∉ V := by
  intro h
  have hv : w ≠ v.val := dist_pos.mp (hw.symm ▸ R.pos)
  exact (R.sep w h hv).ne hw.symm

theorem dist_project (z : Punctured) :
    dist (v.val + R.r • NormedSpace.normalize z.val) v.val = R.r := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_normalize z.property,
    mul_one, Real.norm_eq_abs, abs_of_pos R.pos]

def project : C(Punctured,Base V) where
  toFun z := ⟨v.val + R.r • NormedSpace.normalize z.val, R.avoid (R.dist_project z)⟩
  continuous_toFun := by
    have hn : ∀ z : Punctured, ‖z.val‖ ≠ 0 := fun z => norm_ne_zero_iff.mpr z.property
    unfold NormedSpace.normalize
    fun_prop (disch := aesop)

def start : Base V := R.project unitPoint

theorem start_val : R.start.val = v.val + R.r := by
  change v.val + R.r • NormedSpace.normalize (1 : ℂ) = _
  simp [NormedSpace.normalize,Complex.real_smul]

/-- The positive circle based to the right of the puncture. -/
def circle : Path R.start R.start := (turn 1).map R.project.continuous

theorem circle_apply (t : I) : (R.circle t).val =
    v.val + (R.r : ℂ) * Complex.exp ((t : ℝ) * (2 * Real.pi * Complex.I)) := by
  have h : ‖(turn 1 t).val‖ = 1 := by
    change ‖Complex.exp ((t : ℝ) * ((1 : ℤ) * Splitting.period))‖ = 1
    simp [Complex.norm_exp,Splitting.period]
  change v.val + R.r • NormedSpace.normalize (turn 1 t).val = _
  rw [normalize_eq_self_of_norm_eq_one h, Complex.real_smul]
  simp [turn,Splitting.period]

/-- Use the coordinate in which the starting point becomes 1. -/
def lift (p : Path R.start R.start) : Path unitPoint unitPoint where
  toFun t := ⟨R.r⁻¹ • ((p t).val - v.val), by
    have h : (p t).val ≠ v.val := fun e => (p t).property (e.symm ▸ v.property)
    exact smul_ne_zero (inv_ne_zero R.pos.ne') (sub_ne_zero.mpr h)⟩
  continuous_toFun := by fun_prop
  source' := by
    apply Subtype.ext
    simp [start_val, Complex.real_smul, R.pos.ne']
  target' := by
    apply Subtype.ext
    simp [start_val, Complex.real_smul, R.pos.ne']

theorem project_lift (p : Path R.start R.start) (t : I) :
    (R.project (R.lift p t)).val = v.val + R.r • NormedSpace.normalize ((p t).val - v.val) := by
  change v.val + R.r • NormedSpace.normalize (R.r⁻¹ • ((p t).val - v.val)) = _
  rw [normalize_smul_of_pos (inv_pos.mpr R.pos)]

theorem start_mem (h : Metric.closedBall v.val R.r ⊆ S) : R.start ∈ region V S :=
  h (Metric.mem_closedBall.mpr (R.dist_project unitPoint).le)

end Radius

structure Based (o : Base V) (v : ↥V) where
  radius : Radius v
  stem : Path o radius.start

def Based.loop (b : Based o v) : Path o o := (b.stem.trans b.radius.circle).trans b.stem.symm

def Based.cls (b : Based o v) : FundamentalGroup (Base V) o := fromPath (.mk b.loop)

theorem Based.cls_eq (b : Based o v) : b.cls = via b.stem b.radius.circle b.stem := rfl

/-- Straight-line homotopy for paths whose pointwise joining segments avoid all punctures. -/
theorem straight {y : Base V} (p q : Path x y)
    (h : ∀ t : I, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        a • (p t).val + b • (q t).val ∉ V) : p.Homotopic q := by
  refine ⟨{
    toFun := fun z =>
      ⟨(1 - (z.1 : ℝ)) • (p z.2).val + (z.1 : ℝ) • (q z.2).val,
        h _ _ _ (unitInterval.one_sub_nonneg _) (unitInterval.nonneg _) (sub_add_cancel _ _)⟩
    continuous_toFun := by fun_prop
    map_zero_left := by intro t; apply Subtype.ext; simp
    map_one_left := by intro t; apply Subtype.ext; simp
    prop' := by
      intro s t ht
      apply Subtype.ext
      rcases ht with rfl | rfl <;> simp <;> ring
  }⟩

theorem empty_loops (hc : Convex ℝ S) (he : ∀ z ∈ S, z ∉ V) (hx : x ∈ region V S)
    (a : Path o x) (K : Subgroup (FundamentalGroup (Base V) o)) :
    AllLoops K a (region V S) := by
  intro p hp
  have h : p.Homotopic (.refl x) := by
    apply straight
    intro t u w hu hw huw
    exact he _ (hc (hp (mem_range_self t)) hx hu hw huw)
  rw [via_homotopic _ h, via_refl]
  exact K.one_mem

theorem Radius.retract (R : Radius v) (hc : Convex ℝ S)
    (he : ∀ z ∈ S, z ∈ V → z = v.val)
    (hR : Metric.closedBall v.val R.r ⊆ S)
    (p : Path R.start R.start) (hp : range p ⊆ region V S) :
    p.Homotopic ((R.lift p).map R.project.continuous) := by
  apply straight
  intro t a b ha hb hab
  change a • (p t).val + b • (R.project (R.lift p t)).val ∉ V
  have hc' : (R.project (R.lift p t)).val ∈ S :=
    hR (Metric.mem_closedBall.mpr (R.dist_project (R.lift p t)).le)
  intro hm
  have eq := he _ (hc (hp (mem_range_self t)) hc' ha hb hab) hm
  have hne : (p t).val ≠ v.val := fun e => (p t).property (e.symm ▸ v.property)
  have hz := sub_ne_zero.mpr hne
  have pos := norm_pos_iff.mpr hz
  have hu : 0 < a + b * (R.r * ‖(p t).val - v.val‖⁻¹) := by
    rcases ha.eq_or_lt with h | h
    · have : b = 1 := by linarith
      rw [← h, this, zero_add, one_mul]
      exact mul_pos R.pos (inv_pos.mpr pos)
    · exact add_pos_of_pos_of_nonneg h (mul_nonneg hb (mul_pos R.pos (inv_pos.mpr pos)).le)
  apply smul_ne_zero hu.ne' hz
  rw [R.project_lift, NormedSpace.normalize] at eq
  calc
    _ = a • (p t).val + b • (v.val + R.r • (‖(p t).val - v.val‖⁻¹ • ((p t).val - v.val)))
        - (a+b) • v.val := by module
    _ = 0 := by rw [eq, hab, one_smul, sub_self]

theorem turn_generates (g : FundamentalGroup Punctured unitPoint) :
    ∃ n : ℤ, g = (fromPath (.mk (turn 1))) ^ n := by
  refine ⟨(winding g).toAdd, winding.injective ?_⟩
  rw [map_zpow, winding_turn]
  apply Multiplicative.toAdd.injective
  simp

theorem Radius.all (R : Radius v) (hc : Convex ℝ S)
    (he : ∀ z ∈ S, z ∈ V → z = v.val)
    (hR : Metric.closedBall v.val R.r ⊆ S)
    (a : Path o R.start) {K : Subgroup (FundamentalGroup (Base V) o)}
    (h : via a R.circle a ∈ K) : AllLoops K a (region V S) := by
  intro p hp
  rw [via_homotopic _ (R.retract hc he hR p hp)]
  let f := (transport a).comp (FundamentalGroup.map R.project unitPoint)
  change f (fromPath (.mk (R.lift p))) ∈ K
  obtain ⟨n,hn⟩ := turn_generates (fromPath (.mk (R.lift p)))
  rw [hn, map_zpow]
  exact K.zpow_mem h n

end RPH.Meridian
