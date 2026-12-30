module

public import RPH.ModelHeightLimit
public import Mathlib.Analysis.Complex.Basic

@[expose] public section


/-! Bounded values on one affine open give a complex point on the
same fibre. This uses the topology of the pointwise evaluations. -/
noncomputable section
open Filter CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open scoped Classical Topology
namespace RPH.ModelHeight.Bounded
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {K R : Type} [Field K] [CommRing R] {X : Scheme.{0}}

theorem complex_limit (z : ℕ → ℂ) (h : ∃ C : ℝ, ∀ᶠ n in atInfinity, ‖z n‖ ≤ C) :
    ∃ w : ℂ, Tendsto z atInfinity (𝓝 w) := by
  obtain ⟨c,hc⟩ := h
  have he : Metric.closedBall (0 : ℂ) c ∈ (hyperfilter ℕ).map z := by
    change ∀ᶠ n in atInfinity, z n ∈ Metric.closedBall (0 : ℂ) c
    simpa only [Metric.mem_closedBall,dist_zero_right] using hc
  obtain ⟨w,_,hw⟩ := (isCompact_closedBall (0 : ℂ) c).ultrafilter_le_nhds' _ he
  exact ⟨w,hw⟩

theorem complex_hom (p : ℕ → R →+* ℂ) (h : ∀ r, ∃ C : ℝ, ∀ᶠ n in atInfinity, ‖p n r‖ ≤ C) :
    ∃ q : R →+* ℂ, ∀ r, Tendsto (fun n => p n r) atInfinity (𝓝 (q r)) := by
  choose q hq using fun r => complex_limit _ (h r)
  refine ⟨{
    toFun := q
    map_one' := tendsto_nhds_unique (hq 1) ?_
    map_zero' := tendsto_nhds_unique (hq 0) ?_
    map_add' := fun a b => tendsto_nhds_unique (hq (a+b)) ?_
    map_mul' := fun a b => tendsto_nhds_unique (hq (a*b)) ?_ },hq⟩
  · simpa only [map_one] using (tendsto_const_nhds (x := (1 : ℂ)) (f := atInfinity))
  · simpa only [map_mul] using (hq a).mul (hq b)
  · simpa only [map_zero] using (tendsto_const_nhds (x := (0 : ℂ)) (f := atInfinity))
  · simpa only [map_add] using (hq a).add (hq b)

theorem complex_bound (p : ℕ → R →+* ℂ)
    (h : ∀ r, ∃ C : ℝ, ∀ᶠ n in atInfinity, ‖p n r‖ ≤ C)
    (π : X ⟶ sp K) (i : sp R ⟶ X) (σ : K →+* ℂ)
    (he : ∀ᶠ n in atInfinity, (spMap (p n) ≫ i) ≫ π = spMap σ)
    (u : (R →+* ℂ) → ℝ)
    (hu : let _ : TopologicalSpace (R →+* ℂ) := .induced (fun q => (q : R → ℂ)) inferInstance
          ContinuousOn u {q | (spMap q ≫ i) ≫ π = spMap σ}) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atInfinity, u (p n) ≤ C := by
  let _ : TopologicalSpace (R →+* ℂ) := .induced (fun q => (q : R → ℂ)) inferInstance
  obtain ⟨q,hq⟩ := complex_hom p h
  obtain ⟨r,hr⟩ := Spec.map_surjective (i ≫ π)
  have hx (t : R →+* ℂ) : (spMap t ≫ i) ≫ π = spMap σ ↔ t.comp r.hom = σ := by
    rw [Category.assoc,← hr]
    change spMap t ≫ spMap r.hom = _ ↔ _
    rw [sp_comp]
    exact ⟨fun h => sp_injective h,congrArg spMap⟩
  have hq' : (spMap q ≫ i) ≫ π = spMap σ := by
    apply (hx q).mpr
    ext x
    apply tendsto_nhds_unique (hq (r x))
    exact tendsto_const_nhds.congr' (he.mono fun n hn => (DFunLike.congr_fun ((hx _).mp hn) x).symm)
  have ht : Tendsto p atInfinity (𝓝 q) := by
    have hind : Topology.IsInducing (fun q : R →+* ℂ => (q : R → ℂ)) := ⟨rfl⟩
    exact hind.tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr hq)
  have hb := (hu q hq').tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht,he⟩)
  exact ⟨max (u q) 0 + 1,by positivity,
    (hb.eventually (gt_mem_nhds (show u q < max (u q) 0 + 1 from (le_max_left _ _).trans_lt (lt_add_one _)))).mono
      fun _ h => le_of_lt h⟩

end RPH.ModelHeight.Bounded
