module

public import RPH.ModelHeightCentre
public import RPH.ModelHeightLogInput
public import RPH.HeightBigGlueCoordinates

@[expose] public section


/-! Integral coordinates of a lifted point put its centre in the
specified open of any common arithmetic model. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Vojta
open RPH.ModelHeight.Fibre RPH.Projection RPH.Laurent
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
attribute [local instance] RPH.ProjectiveLine.proper RPH.ProjectiveLine.chart_open
variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω}
local notation "P₁" => RPH.ProjectiveLine.line
local notation "j₀" => RPH.ProjectiveLine.chart

theorem Arithmetic.extension {X : Scheme.{0}} {π : X ⟶ sp K}
    [IsProper π] [AlgebraicGeometry.IsIntegral X] (M : Arithmetic π)
    (setup : Setup) (p : Pt π K) (v : FinitePlace K) :
    ∃ y, M.Extends p v y := by
  obtain ⟨A⟩ := RPH.ProjectiveLine.pencil
  let u := specZIsTerminal.from M.Y ≫ atValue (1 : ℤ) ≫ j₀
  let H := pb u A.H
  have hH := (setup.line _).pull u _ A.lineBundle
  let m := M.model H hH
  have hl := (setup.line _).pull M.j H hH
  obtain ⟨b⟩ := (setup.line _).coords _ hl
  exact ((((setup.arithmetic π).weil _ hl).orders m b p).extendsOne v.maximalIdeal).exists

namespace Cover
variable (V : Cover f P ρ η) (M : Arithmetic V.π)
    (q : Index f.s l → (M.Y ⟶ P₁)) (hq : ∀ i, M.j ≫ q i = V.q i)

include hq in
theorem interior_iff (z : V.X) :
    M.j z ∈ commonOpen q (fun _ => j₀) ↔ z ∉ V.D.support := by
  change _ ↔ z ∉ (V.D.support : Set V.X)
  rw [V.boundary,Set.notMem_compl_iff]
  change (∀ i, q i (M.j z) ∈ Set.range j₀) ↔ (∀ i, V.q i z ∈ Set.range j₀)
  simp_rw [← hq]
  rfl

include hq in
theorem interior_centre (y : V.R →ₐ[K] K) (v : FinitePlace K)
    (hv : ∀ i, v (y (V.u i)) ≤ 1)
    (p : sp (Ov v.maximalIdeal) ⟶ M.Y) (hp : M.Extends (chartPoint V.i V.hi y) v p) :
    supp p ∈ commonOpen q (fun _ => j₀) := by
  let w := v.maximalIdeal
  let g := algebraMap K (Kv w)
  let r (i) : Ov w := ⟨g (y (V.u i)),integral_completion v _ (hv i)⟩
  have h : Function.Injective (Ov w).subtype := fun _ _ h => Subtype.ext h
  have : ProjectiveLine.line.IsSeparated := ⟨inferInstance⟩
  refine reduction h q _ p r ?_ (IsLocalRing.closedPoint _)
  intro i
  rw [← Category.assoc,hp,Category.assoc,Category.assoc,hq]
  change pull g ≫ (pull y.toRingHom ≫ V.i) ≫ _ = _
  rw [Category.assoc,V.hq,← Category.assoc (pull y.toRingHom),atValue_map,
    ← Category.assoc,atValue_map]
  rfl

end Cover
end RPH.ModelHeight
