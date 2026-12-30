module

public import RPH.HeightBigGeneric
public import RPH.ModelHeightCover
public import RPH.ModelHeightFrame

@[expose] public section


/-! Choosing field generators before the resolution and using the same
family of sections for bigness and for the upper bound on the height. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.Projection RPH.Laurent RPH.Series
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper

variable {K E Ω I : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω}

local notation "κ₀" => RingHom.comp (algebraMap (RingOf E f.s l) Ω)
  (algebraMap E (RingOf E f.s l))

theorem field_generators [Algebra (TorusField E f.s l) Ω]
    [IsScalarTower (RingOf E f.s l) (TorusField E f.s l) Ω]
    [FiniteDimensional (TorusField E f.s l) Ω]
    (hρ : FiniteParameters ρ) :
    let _ := (RingHom.comp κ₀ ρ).toAlgebra
    ∃ W : Finset Ω, IntermediateField.adjoin K (↑W : Set Ω) = ⊤ := by
  intro _
  exact IntermediateField.fg_top_iff.mpr (covering_field (s := f.s) (l := l) ρ hρ)

namespace Cover
variable (V : Cover f P ρ η) {H : V.X.Modules}

abbrev fieldPoint := spMap V.ι ≫ V.i

theorem big_of_generating_ratios (setup : Setup) (hh : IsLine H)
    (W : Finset Ω)
    (hw : let _ := (RingHom.comp κ₀ ρ).toAlgebra
          Algebra.IsAlgebraic (IntermediateField.adjoin K (↑W : Set Ω)) Ω)
    (b : StalkCoordinates H) (s₀ : Γ(H,⊤))
    (h₀ : OAI.NumberTheory.Vojta.value b s₀ V.fieldPoint trivial ≠ 0)
    (hs : ∀ w ∈ W, ∃ s : Γ(H,⊤), OAI.NumberTheory.Vojta.value b s V.fieldPoint trivial /
      OAI.NumberTheory.Vojta.value b s₀ V.fieldPoint trivial = w) :
    Big V.π H := by
  let _ := (RingHom.comp κ₀ ρ).toAlgebra
  have hy : V.fieldPoint ≫ V.π = spMap (algebraMap K Ω) := by
    rw [fieldPoint, Category.assoc, V.hi, spMap, spMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show V.ι.comp (algebraMap K V.R) = algebraMap K Ω from RingHom.ext V.hc]
  refine big_of_algebraic_ratios setup hh _ hy (Dimension.chart_generic V.i V.ι V.inj)
    b s₀ h₀ ((↑) : (↑W : Set Ω) → Ω) (fun w => hs _ w.property) ?_
  rw [Subtype.range_coe]
  exact hw

/-- A single trivialization of the integral sections, tested on the
generic point as well as on rational points of the chart. -/
theorem big_and_integral_generators [Fintype I] (setup : Setup) (hh : IsLine H)
    (W : Finset Ω)
    (hw : let _ := (RingHom.comp κ₀ ρ).toAlgebra
          Algebra.IsAlgebraic (IntermediateField.adjoin K (↑W : Set Ω)) Ω)
    (d : Metric V.π H) (s : I → Γ(d.m.ext,⊤)) (g : I → V.R) (c₀ : ℝ)
    (hc : 0 < c₀) (hgen : ∀ y : d.m.Y, ∃ k, Generates d.m.ext (s k) y trivial)
    (hlow : d.lower s c₀) (h₁ : ∃ k, g k = 1)
    (hg : ∀ w ∈ W, ∃ j, V.ι (g j) = w)
    (hval : ∀ (F : Type) [Field F] [Algebra K F] (y : V.R →ₐ[K] F),
      ∃ z : F, z ≠ 0 ∧ ∀ j, OAI.NumberTheory.Vojta.value d.b (restrictSection d.m (s j))
        (spMap y.toRingHom ≫ V.i) (by simp) = z * y (g j)) :
    Big V.π H ∧ IntegralGenerators V.i V.hi V.ι d (RingHom.id Ω) := by
  refine ⟨?_,I,inferInstance,s,g,c₀,hc,hgen,hlow,fun j => ⟨_,rfl⟩,h₁,fun y => hval K y⟩
  let _ := (RingHom.comp κ₀ ρ).toAlgebra
  let y : V.R →ₐ[K] Ω := { V.ι with commutes' := V.hc }
  obtain ⟨z,hz,h⟩ := hval Ω y
  obtain ⟨j,hj⟩ := h₁
  have h' (i : I) : OAI.NumberTheory.Vojta.value d.b (restrictSection d.m (s i)) V.fieldPoint trivial =
      z * V.ι (g i) := h i
  have h₀ : OAI.NumberTheory.Vojta.value d.b (restrictSection d.m (s j)) V.fieldPoint trivial = z := by
    rw [h',hj,map_one,mul_one]
  apply V.big_of_generating_ratios setup hh W hw d.b (restrictSection d.m (s j)) (h₀ ▸ hz)
  intro w hW
  obtain ⟨i,hi⟩ := hg w hW
  refine ⟨restrictSection d.m (s i),?_⟩
  erw [h' i,h₀,hi,mul_div_cancel_left₀ _ hz]

end Cover
end RPH.ModelHeight
