module

public import RPH.ModelHeightUnit
public import RPH.HeightBigHermitian

@[expose] public section


/-! For the maximum metric and sections generating over the ring of
integers, the Weil height equals the projective height of their values
with the absolute-degree normalization. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta Height
open RPH.Moving
open scoped Classical
namespace RPH.ModelHeight.Metric
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {K I : Type} [Field K] [NumberField K] [Fintype I] [Nonempty I]
    {X : Scheme.{0}} {π : X ⟶ sp K} {L : X.Modules}
    (d : Metric π L) (x : Pt π K) [AlgebraicGeometry.IsIntegral X] [IsProper π]
    (setup : Setup) (hl : IsLine L)
    (s : I → Γ(d.m.ext,⊤)) (hs : ∀ y : d.m.Y, ∃ i, Generates d.m.ext (s i) y trivial)

include setup hl hs in
theorem finite_maximum (a : K) (ha : a ≠ 0) (g : I → K)
    (hg : ∀ i, d.sections x s i = a * g i)
    (v : FinitePlace K) : d.finite x a v = Real.log (supNorm v.val g) := by
  obtain ⟨r,hr,hb⟩ := d.generator_norm x setup hl s hs a ha g hg v
  obtain ⟨hp,he⟩ := d.equation_log x a setup hl ha v hr
  have hu : v r * supNorm v.val g ≤ 1 := by
    rw [supNorm,Real.mul_iSup_of_nonneg hp.le]
    apply ciSup_le
    intro i
    change v.val r * v.val (g i) ≤ 1
    rw [← map_mul]
    apply d.integral_equation x setup hl (s i) v
    obtain ⟨y,hy,U,hu,t,ht,hx,rfl⟩ := hr
    refine ⟨y,hy,U,hu,t,ht,hx,?_⟩
    change _ = d.sections x s i / _
    rw [hg,div_mul_eq_mul_div]
  have hm := congrArg Real.log (le_antisymm hu hb)
  have hpos : 0 < supNorm v.val g := pos_of_mul_pos_right (zero_lt_one.trans_le hb) hp.le
  rw [Real.log_mul hp.ne' hpos.ne',Real.log_one] at hm
  exact he.trans (neg_eq_of_add_eq_zero_right hm)

omit [AlgebraicGeometry.IsIntegral X] [IsProper π] [NumberField K] [Fintype I] [Nonempty I] in
include setup in
theorem maximum_at (w : InfinitePlace K) :
    d.maximum s (spMap w.embedding ≫ x.val) = supNorm w.val (d.sections x s) := by
  have hv (i : I) : d.complexSections s (spMap w.embedding ≫ x.val) i =
      w.embedding (d.sections x s i) := by
    obtain ⟨_,hv⟩ := (setup.fibre d.b x.val).natural w.embedding
      (restrictSection d.m (s i)) (by simp)
    exact hv
  simp only [maximum,hv,InfinitePlace.norm_embedding_eq,supNorm]
  rfl

include setup hl hs in
theorem normalized_height :
    Module.finrank ℚ K *
      (d.normalized s setup (d.generic_generation s hs) (d.regular_ratios s)).height x =
      logHeight (d.sections x s) := by
  let D := d.normalized s setup (d.generic_generation s hs) (d.regular_ratios s)
  have hn : d.sections x s ≠ 0 := by
    obtain ⟨i,hi⟩ := d.generic_generation s hs (supp x.val)
    exact fun h => ((setup.fibre d.b x.val).unit _ _ hi).ne_zero (congrFun h i)
  have hf : D.finite x 1 = fun v => Real.log (supNorm v.val (d.sections x s)) := by
    funext v
    exact d.finite_maximum x setup hl s hs 1 one_ne_zero _ (fun _ => (one_mul _).symm) v
  have ha (w : InfinitePlace K) : D.arch x 1 w =
      (w.mult : ℝ) * Real.log (supNorm w.val (d.sections x s)) := by
    change -((w.mult : ℝ) * Real.log
      ((d.maximum s (spMap w.embedding ≫ x.val))⁻¹ * ‖w.embedding 1‖)) = _
    rw [d.maximum_at x setup s,map_one,norm_one,mul_one,Real.log_inv,mul_neg,neg_neg]
  rw [← D.degree_height x 1 setup hl one_ne_zero ∅,height_split ∅ hn]
  simp only [included,away,hf,ha,localSum,outside,Finset.sum_empty,zero_add,add_zero,sub_zero]
  exact add_comm _ _

end RPH.ModelHeight.Metric
