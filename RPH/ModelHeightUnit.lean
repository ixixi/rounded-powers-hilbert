module

public import RPH.ModelHeightPull

@[expose] public section


/-! Integral sections of the extended line have norm at most one at
all finite places. For the normalized metric the chosen generators
have the same upper bound at every archimedean place. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {K I : Type} [Field K] [NumberField K] [Fintype I] [Nonempty I]
    {X : Scheme.{0}} {π : X ⟶ sp K} {L : X.Modules}

theorem finite_le_one (w : Primes K) {x : K}
    (hx : valV w (algebraMap K (Kv w) x) ≤ 1) : FinitePlace.mk w x ≤ 1 := by
  have hh : w.valuation K x ≤ 1 := by
    rw [← w.valuedAdicCompletion_eq_valuation']
    exact hx
  rw [FinitePlace.mk_apply,FinitePlace.norm_embedding']
  simpa using (WithZeroMulInt.toNNReal_strictMono
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)).monotone hh

namespace Metric
variable (d : Metric π L) (x : Pt π K) [AlgebraicGeometry.IsIntegral X] [IsProper π]
    (setup : Setup) (hl : IsLine L)

include setup hl in
theorem integral_equation (s : Γ(d.m.ext,⊤)) (v : FinitePlace K) {r : K}
    (h : d.Equation x (OAI.NumberTheory.Vojta.value d.b (restrictSection d.m s) x.val
      (by simp)) v r) : v r ≤ 1 := by
  obtain ⟨y,hy,U,hu,t,ht,hx,rfl⟩ := h
  let w := v.maximalIdeal
  obtain ⟨c⟩ := (setup.line _).coords d.m.ext d.m.line
  obtain ⟨z,hz,hz',_⟩ := (((setup.arithmetic π).weil L hl).orders d.m d.b x).lattice w y hy c
  obtain ⟨_,hs'⟩ := hz' ⊤ trivial s
  obtain ⟨_,ht'⟩ := hz' U hu t
  have hv := unit_val w ((setup.fibre c y).unit t hu (ht _ hu))
  rw [← FinitePlace.mk_maximalIdeal v]
  apply finite_le_one
  rw [map_div₀,← hs',← ht',mul_div_mul_left _ _ hz,map_div₀,hv,div_one]
  exact (OAI.NumberTheory.Vojta.value c s y trivial).property

include setup hl in
theorem finite_section (s : Γ(d.m.ext,⊤)) (v : FinitePlace K)
    (hs : OAI.NumberTheory.Vojta.value d.b (restrictSection d.m s) x.val (by simp) ≠ 0) :
    Real.exp (-d.finite x (OAI.NumberTheory.Vojta.value d.b
      (restrictSection d.m s) x.val (by simp)) v) ≤ 1 := by
  obtain ⟨r,hr⟩ := d.equation_exists x _ setup hl hs v
  obtain ⟨hp,he⟩ := d.equation_log x _ setup hl hs v hr
  rw [he,neg_neg,Real.exp_log hp]
  exact d.integral_equation x setup hl s v hr

omit [AlgebraicGeometry.IsIntegral X] [IsProper π] [NumberField K] [Nonempty I] in
include setup in
theorem complex_section (s : I → Γ(d.m.ext,⊤)) (h : d.GenericGeneration s)
    (k : I) (w : InfinitePlace K) :
    (d.maximum s (spMap w.embedding ≫ x.val))⁻¹ * ‖w.embedding (d.sections x s k)‖ ≤ 1 := by
  obtain ⟨_,hv⟩ := (setup.fibre d.b x.val).natural w.embedding
    (restrictSection d.m (s k)) (by simp)
  apply (inv_mul_le_iff₀ (d.maximum_pos s setup h _)).mpr
  rw [mul_one]
  have he : d.complexSections s (spMap w.embedding ≫ x.val) k = w.embedding (d.sections x s k) := hv
  rw [← he]
  exact Finite.le_ciSup (fun i => ‖d.complexSections s _ i‖) k

include setup hl in
theorem normalized_unit (s : I → Γ(d.m.ext,⊤)) (h : d.GenericGeneration s)
    (hr : d.RegularRatios s) (k : I) (hs : d.sections x s k ≠ 0)
    (S : Finset (FinitePlace K)) (v : Moving.Place S) :
    (d.normalized s setup h hr).normAt x (d.sections x s k) S v ≤ 1 := by
  cases v with
  | inl w => exact d.complex_section x setup s h k w
  | inr v => exact d.finite_section x setup hl (s k) v.val hs

end Metric
end RPH.ModelHeight
