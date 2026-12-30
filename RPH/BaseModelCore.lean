module

public import RPH.ProjectiveModel

@[expose] public section


/-! A smooth projective model of the parameter field and a morphism
from a resolved covering model, with the prescribed map of fields. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.Projection RPH.GenericLaurent RPH.Laurent RPH.Series
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral Cover.op
attribute [local instance] RPH.ProjectiveLine.proper RPH.ProjectiveLine.chart_open

local notation "P₁" => RPH.ProjectiveLine.line
local notation "j₀" => RPH.ProjectiveLine.chart

variable {K E Ω I : Type} [Field K] [NumberField K] [Field E] [Field Ω]

/-- A model of the parameter field, independent of the covering field.
Every prescribed parameter defines a morphism to the projective line. -/
structure Base (ρ : K →+* E) (x : I → E) where
  R : Type
  [ring : CommRing R]
  [alg : Algebra K R]
  [ft : Algebra.FiniteType K R]
  [dom : IsDomain R]
  X : Scheme.{0}
  π : X ⟶ sp K
  [sm : Smooth π]
  [proper : IsProper π]
  [integral : AlgebraicGeometry.IsIntegral X]
  proj : OAI.NumberTheory.Vojta.Projective π
  i : sp R ⟶ X
  [op : IsOpenImmersion i]
  hi : i ≫ π = spMap (algebraMap K R)
  ι : R →+* E
  inj : Function.Injective ι
  field : ∀ y : E, ∃ a b : R, ι b ≠ 0 ∧ ι a / ι b = y
  hc : ∀ a, ι (algebraMap K R a) = ρ a
  u : I → R
  hu : ∀ j, ι (u j) = x j
  q : I → (X ⟶ P₁)
  hq : ∀ j, i ≫ q j = atValue (u j) ≫ j₀

attribute [local instance] Base.ring Base.alg Base.ft Base.dom Base.integral Base.op

variable {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {x : I → E}
local notation "κ₀" => RingHom.comp (algebraMap (RingOf E f.s l) Ω)
  (algebraMap E (RingOf E f.s l))

/-- The projection to the parameter model agrees with the given
inclusion of parameter functions on the chosen affine charts. -/
structure OverBase (V : Cover f P ρ η) (B : Base ρ x) where
  proj : V.X ⟶ B.X
  over : proj ≫ B.π = V.π
  map : B.R →ₐ[K] V.R
  comm : ∀ z, V.ι (map z) = κ₀ (B.ι z)
  restrict : V.i ≫ proj = spMap map.toRingHom ≫ B.i

end RPH.ModelHeight
