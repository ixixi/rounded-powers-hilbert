module

public import RPH.ModelHeightApply

@[expose] public section


/-! Generation on an integral model implies the finite-place supremum
bound. Compare a generator at the closed point with a frame on an open
neighbourhood through the same lattice in the completed field. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.Moving
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {K I : Type} [Field K] [NumberField K] [Fintype I]
    {X : Scheme.{0}} {π : X ⟶ sp K} {L : X.Modules}

theorem unit_val (w : Primes K) {x : Ov w} (hx : IsUnit x) :
    valV w (x : Kv w) = 1 := by
  refine le_antisymm x.property (not_lt.mp fun h => ?_)
  exact (Valuation.mem_maximalIdeal_iff _ (valV w)).mpr h hx

theorem unit_norm (w : Primes K) {x : K}
    (hx : valV w (algebraMap K (Kv w) x) = 1) : FinitePlace.mk w x = 1 := by
  have hh : w.valuation K x = 1 := by
    rw [← w.valuedAdicCompletion_eq_valuation']
    exact hx
  rw [FinitePlace.mk_apply,FinitePlace.norm_embedding',hh]
  simp

namespace Metric
variable (d : Metric π L) (x : Pt π K) [AlgebraicGeometry.IsIntegral X] [IsProper π]
    (setup : Setup) (hl : IsLine L)

include setup hl in
theorem generator_ratio (w : Primes K) (y : sp (Ov w) ⟶ d.m.Y)
    (hy : Extends d.m x w y) {U V : d.m.Y.Opens} (hs : supp y ∈ U) (ht : supp y ∈ V)
    (s : Γ(d.m.ext,U)) (t : Γ(d.m.ext,V))
    (hs' : Generates d.m.ext s (supp y) hs) (ht' : Generates d.m.ext t (supp y) ht)
    (hx : supp x.val ∈ d.m.j ⁻¹ᵁ U) (hx' : supp x.val ∈ d.m.j ⁻¹ᵁ V) :
    FinitePlace.mk w (OAI.NumberTheory.Vojta.value d.b (restrictSection d.m s) x.val hx /
      OAI.NumberTheory.Vojta.value d.b (restrictSection d.m t) x.val hx') = 1 := by
  obtain ⟨c⟩ := (setup.line _).coords d.m.ext d.m.line
  obtain ⟨z,hz,hz',_⟩ := (((setup.arithmetic π).weil L hl).orders d.m d.b x).lattice w y hy c
  obtain ⟨_,hs''⟩ := hz' U hs s
  obtain ⟨_,ht''⟩ := hz' V ht t
  have hu := unit_val w ((setup.fibre c y).unit s hs hs')
  have hv := unit_val w ((setup.fibre c y).unit t ht ht')
  apply unit_norm
  rw [map_div₀,← hs'',← ht'',mul_div_mul_left _ _ hz,map_div₀,hu,hv,div_one]

def sections (s : I → Γ(d.m.ext, ⊤)) (i : I) : K :=
  OAI.NumberTheory.Vojta.value d.b (restrictSection d.m (s i)) x.val (by simp)

variable (s : I → Γ(d.m.ext, ⊤))
    (hs : ∀ y : d.m.Y, ∃ i, Generates d.m.ext (s i) y trivial)
    (a : K) (ha : a ≠ 0) (g : I → K) (hg : ∀ i, d.sections x s i = a * g i)

include setup hl hs ha hg in
theorem generator_norm (v : FinitePlace K) :
    ∃ r, d.Equation x a v r ∧ 1 ≤ v r * supNorm v.val g := by
  obtain ⟨r,hr⟩ := d.equation_exists x a setup hl ha v
  refine ⟨r,hr,?_⟩
  obtain ⟨y,hy,U,hu,t,ht,hx,rfl⟩ := hr
  obtain ⟨i,hi⟩ := hs (supp y)
  have h := d.generator_ratio x setup hl v.maximalIdeal y hy (U := ⊤) (V := U) trivial hu
    (s i) t hi (ht _ hu) (by simp) hx
  rw [FinitePlace.mk_maximalIdeal] at h
  change v (d.sections x s i / _) = 1 at h
  rw [hg,mul_div_right_comm,map_mul] at h
  exact h.ge.trans (mul_le_mul_of_nonneg_left (Finite.le_ciSup (fun j => v (g j)) i)
    (v.val.nonneg _))

include setup hl hs ha hg in
theorem generated_at (S : Finset (FinitePlace K))
    (c : InfinitePlace K → ℝ)
    (hc : ∀ w, c w ≤ d.H.scale (spMap w.embedding ≫ x.val) * supNorm w.val (d.sections x s)) :
    d.GeneratesAt x a S (Sum.elim c (fun _ => 1)) g := by
  refine ⟨fun v _ => d.generator_norm x setup hl s hs a ha g hg v,?_⟩
  rintro (w|v)
  · have hn : Nonempty I := by
      exact ⟨(hs (d.m.j (supp x.val))).choose⟩
    refine (hc w).trans ?_
    change _ ≤ d.H.scale _ * ‖w.embedding a‖ * supNorm w.val g
    rw [mul_assoc,InfinitePlace.norm_embedding_eq]
    refine mul_le_mul_of_nonneg_left ?_ (d.H.pos _).le
    apply ciSup_le
    intro i
    rw [hg,map_mul]
    exact mul_le_mul_of_nonneg_left (Finite.le_ciSup (fun j => w (g j)) i) (w.val.nonneg _)
  · obtain ⟨r,hr,hr'⟩ := d.generator_norm x setup hl s hs a ha g hg v.val
    obtain ⟨hp,he⟩ := d.equation_log x a setup hl ha _ hr
    simp only [normAt,Sum.elim_inr,he,neg_neg,Real.exp_log hp]
    exact hr'

end Metric
end RPH.ModelHeight
