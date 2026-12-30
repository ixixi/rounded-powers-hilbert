module

public import RPH.LogSections
public import RPH.ModelHeightCover

@[expose] public section


/-! The local differential calculation on the smooth projective cover.
The hypotheses record local parameters, bases, and the charts of the
projective lines. No effectivity for J or for any translate is input. -/
noncomputable section
open Module NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.Box RPH.Moving RPH.Projection RPH.ModelHeight RPH.Laurent RPH.Series
namespace RPH.LogForm
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper

variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω}
    (V : Cover f P ρ η)
local notation "R₀" => RingOf E f.s l
local notation "κ₀" => RingHom.comp (algebraMap R₀ Ω) (algebraMap E R₀)
variable [Algebra K E] [Algebra E Ω] [Algebra K Ω]

/-- Coordinates in the stalk at a point of the resolved cover. -/
structure LocalData (y : V.X) where
  [ka : Algebra K (O y)]
  [oa : Algebra (O y) Ω]
  [tower : IsScalarTower K (O y) Ω]
  [frac : IsFractionRing (O y) Ω]
  constants : ∀ z : K, κ₀ (ρ z) = algebraMap K Ω z
  m : ℕ
  d : Fin m → O y
  prime : ∀ i, Prime (d i)
  boundary : idealAt V.D y = Ideal.span {∏ i, d i}
  n : ℕ
  b : Basis (Slots (Fin n) f.s l) (O y) (KaehlerDifferential K (O y))
  x : Fin n → O y
  base : Fin n → E
  independent : IsTranscendenceBasis K base
  pullback : algebraMap (O y) Ω ∘ x = algebraMap E Ω ∘ base
  r : Ω
  a₀ : O y
  nonzero : r ≠ 0
  effective : a₀ ≠ 0
  cleared : r * algebraMap (O y) Ω a₀ ∈ (algebraMap (O y) Ω).range
  t : ∀ i, TorusChart d (torusIn E Ω (s := f.s) l i)
  h₀ : Fin l → O y
  zero : ∀ i, AffineChart d (affineIn E Ω f.s i) (h₀ i)
  h : RPH.Place K → Fin l → O y
  affine : ∀ v i, AffineChart d (V.ι (translated f P V.u V.tor v i)) (h v i)

namespace LocalData
variable {V} {y : V.X} (B : LocalData V y)

def embed : O y →+* Ω := let _ := B.oa; algebraMap (O y) Ω

def j : Ω :=
  let _ := B.ka
  let _ := B.oa
  have := B.tower
  have := B.frac
  J B.d B.b B.x (torusIn E Ω l) (affineIn E Ω f.s) B.r B.a₀

theorem regular_zero : B.j * B.embed (∏ i, B.h₀ i) ∈ B.embed.range := by
  let _ := B.ka
  let _ := B.oa
  have := B.tower
  have := B.frac
  exact zero_effective (E := E) f B.d B.prime B.b B.x B.t B.cleared B.h₀ B.zero

theorem regular (v : RPH.Place K) :
    B.j * B.embed (∏ i, B.h v i) ∈ B.embed.range := by
  let _ := B.ka
  let _ := B.oa
  have := B.tower
  have := B.frac
  exact chart_effective f P V.ι V.u V.tor (fun z => (V.hc z).trans (B.constants z)) V.hu V.ht B.d B.prime B.b B.x B.t B.cleared
    v (B.h v) (B.affine v)

variable [IsScalarTower K E Ω] [IsScalarTower E (RingOf E f.s l) Ω]
    [Algebra (TorusField E f.s l) Ω] [IsScalarTower (RingOf E f.s l) (TorusField E f.s l) Ω]
    [FiniteDimensional (TorusField E f.s l) Ω]

theorem j_ne_zero : B.j ≠ 0 := by
  let _ := B.ka
  let _ := B.oa
  have := B.tower
  have := B.frac
  let b := genericFrame Ω B.b
  let g := algebraMap (O y) Ω
  have hn {x : O y} (hx : x ≠ 0) : g x ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hx
  change B.r * (topMatrix (dualDeriv b) (row (dualDeriv b) ∘ (algebraMap (O y) Ω ∘ B.x))
    (torusIn E Ω l) (affineIn E Ω f.s)).det * g (∏ i, B.d i) * g B.a₀ ≠ 0
  rw [B.pullback]
  exact mul_ne_zero (mul_ne_zero (laurent_nonzero b B.independent B.nonzero)
    (hn (Finset.prod_ne_zero_iff.mpr (fun i _ => (B.prime i).ne_zero)))) (hn B.effective)

end LocalData

end RPH.LogForm
