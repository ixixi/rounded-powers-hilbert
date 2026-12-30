module

public import RPH.ModelHeightCorrection
public import RPH.ModelHeightLogInput

@[expose] public section


/-! Shrink the lift once for the prescribed logarithmic frame and
both base lines. The last section is the selected arithmetic form. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.Projection RPH.Laurent RPH.Series
open scoped Classical
namespace RPH.ModelHeight.Cover
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper Family.ft
variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K}
    {P : Split (f.W c) p l} [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω}
    (V : Cover f P ρ η) {M : Arithmetic V.π} {F : Family (V.i ≫ M.j) V.ι}
    {n : ℕ} {e : E} (D : V.Correction M F n e)
local notation "κ₀" => RingHom.comp (algebraMap (RingOf E f.s l) Ω)
  (algebraMap E (RingOf E f.s l))
local notation "valOf" => OAI.NumberTheory.Vojta.value

theorem auxiliary_open {B : V.X.Modules} (b : Metric V.π B) (hb : V.IntegralNear b κ₀)
    (W : V.X.Opens) (hw : supp V.fieldPoint ∈ W) :
    ∃ (r : V.R) (hr : r ≠ 0), let Z := V.localize r hr
      (∀ z, Z.i z ∈ W) ∧ IntegralGenerators Z.i Z.hi Z.ι b κ₀ ∧
      IntegralGenerators Z.i Z.hi Z.ι D.d κ₀ ∧
      ∀ y : Z.R →ₐ[K] K, let x := chartPoint Z.i Z.hi y
                         let a := valOf D.d.b (V.fromFamily M D.G D.j) x.val trivial
                         a ≠ 0 ∧
                           (∀ (v : FinitePlace K) (t : K), D.d.Equation x a v t → v t ≤ 1) ∧
                           (∀ S : Finset (FinitePlace K), ∀ v, D.d.normAt x a S v ≤ 1) := by
  obtain ⟨U,hU,hu⟩ := hb
  obtain ⟨Y,hY,hy⟩ := D.generated
  obtain ⟨T,hT,ht⟩ := D.controlled
  obtain ⟨r,hr,h⟩ := V.shrink_into (W ⊓ U ⊓ Y ⊓ T) ⟨⟨⟨hw,hU⟩,hY⟩,hT⟩
  refine ⟨r,hr,fun z => (h z).1.1.1,hu r hr (fun z => (h z).1.1.2),
    hy r hr (fun z => (h z).1.2),fun y => ?_⟩
  let Z := V.localize r hr
  exact ht (chartPoint Z.i Z.hi y)
    (h (supp (spMap ((algebraMap K K).comp y.toRingHom)))).2

end RPH.ModelHeight.Cover
