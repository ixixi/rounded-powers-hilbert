module

public import RPH.BaseModelProduct

@[expose] public section


/-! The map to every compactified chart has the same parameter
projection. Its reduced inverse boundary is independent of the chart,
including the untranslated chart indexed by none. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.Projection RPH.GenericLaurent RPH.Laurent RPH.Series RPH.ProjectiveLine
open scoped Classical
namespace RPH.ModelHeight.OverBase
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Base.ring Base.alg Base.ft Base.dom Base.integral Base.op
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral Cover.op

variable {K E Ω I : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {x : I → E}
    {V : Cover f P ρ η} {B : Base ρ x} (τ : OverBase V B)

def affineValue (V : Cover f P ρ η) (v : Option (RPH.Place K)) (j : Fin l) : V.R :=
  match v with
  | none => V.u (.inr j)
  | some w => translated f P V.u V.tor w j

local notation "T" => ChartTarget.space B.X f.s l
local notation "π₀" => ChartTarget.coord B.X f.s l
local notation "D₀" => ChartTarget.D B.X f.s l

theorem chart_at (v : Option (RPH.Place K)) :
    ∃ g : V.X ⟶ T, g ≫ prod.fst = τ.proj ∧
      (∀ a, g ≫ π₀ (.inl a) = V.q (.inl (a,true))) ∧
      (∀ j, V.i ≫ g ≫ π₀ (.inr j) =
        atValue (affineValue V v j) ≫ RPH.ProjectiveLine.chart) ∧
      (V.D.support : Set V.X) = g ⁻¹' ((D₀).support : Set T) := by
  let t (a : Fin f.s) := V.q (.inl (a,true))
  have h : ∃ w : Fin l → (V.X ⟶ line),
      (∀ j, V.i ≫ w j = atValue (affineValue V v j) ≫ RPH.ProjectiveLine.chart) ∧
      (V.D.support : Set V.X) = (ChartTarget.lift τ.proj t w) ⁻¹' ((D₀).support : Set T) := by
    cases v with
    | none =>
      refine ⟨fun j => V.q (.inr j),fun j => V.hq _,?_⟩
      rw [ChartTarget.preimage]
      exact base_boundary V
    | some w =>
      obtain ⟨u,hu,hd⟩ := common_boundary V w
      refine ⟨u,hu,?_⟩
      rw [ChartTarget.preimage]
      exact hd
  obtain ⟨w,hw,hd⟩ := h
  refine ⟨ChartTarget.lift τ.proj t w,ChartTarget.lift_base ..,?_,?_,hd⟩
  · intro a
    exact ChartTarget.lift_coord _ _ _ (.inl a)
  · intro j
    rw [ChartTarget.lift_coord]
    exact hw j

theorem charts :
    ∃ g : Option (RPH.Place K) → (V.X ⟶ T), ∀ v,
      g v ≫ prod.fst = τ.proj ∧
      g v ≫ prod.fst ≫ B.π = V.π ∧
      (∀ a, g v ≫ π₀ (.inl a) = V.q (.inl (a,true))) ∧
      (∀ j, V.i ≫ g v ≫ π₀ (.inr j) =
        atValue (affineValue V v j) ≫ RPH.ProjectiveLine.chart) ∧
      (V.D.support : Set V.X) = g v ⁻¹' ((D₀).support : Set T) ∧
      V.D.radical = ((D₀).comap (g v)).radical := by
  choose g hg using τ.chart_at
  refine ⟨g,fun v => ?_⟩
  obtain ⟨hb,ht,hw,hd⟩ := hg v
  refine ⟨hb,by rw [← Category.assoc,hb,τ.over],ht,hw,hd,?_⟩
  rw [← Scheme.IdealSheafData.vanishingIdeal_support,
    ← Scheme.IdealSheafData.vanishingIdeal_support,Scheme.IdealSheafData.support_comap]
  exact congrArg Scheme.IdealSheafData.vanishingIdeal (SetLike.coe_injective hd)

end RPH.ModelHeight.OverBase
