module

public import RPH.ModelCommonBig
public import RPH.BasePullReach

@[expose] public section


/-! Keep the base, chart and projection through shrinking. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.LogForm RPH.Projection RPH.Laurent RPH.Series
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper Family.ft

variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω}
local notation "κ₀" => RingHom.comp (algebraMap (RingOf E f.s l) Ω)
  (algebraMap E (RingOf E f.s l))

attribute [local instance] Base.ring Base.alg Base.ft Base.dom Base.integral Base.op
variable {I : Type} {x : I → E}
    {V : Cover f P ρ η} {B : Base ρ x} (τ : OverBase V B)
local notation "T" => ChartTarget.space B.X f.s l
local notation "J" => I ⊕ Fin f.s ⊕ Fin l
local notation "π₀" => ChartTarget.coord B.X f.s l

namespace OverBase

variable [Algebra (TorusField E f.s l) Ω]
    [IsScalarTower (RingOf E f.s l) (TorusField E f.s l) Ω]
    [FiniteDimensional (TorusField E f.s l) Ω]

variable [Fintype I]

set_option maxHeartbeats 1350000 in
theorem chart_of_over (setup : Setup) (A : Pencil) {n : ℕ} (u : Fin n → E)
    (hu : let _ := ρ.toAlgebra; IsTranscendenceBasis K u)
    (hj : ∀ i, u i ∈ Set.range x)
    (g : V.X ⟶ T) (hb : g ≫ prod.fst = τ.proj)
    (ht : ∀ i, g ≫ π₀ (.inl i) = V.q (.inl (i,true)))
    (hz : ∀ j, V.i ≫ g ≫ π₀ (.inr j) =
      atValue (affineValue V none j) ≫ ProjectiveLine.chart)
    (r : V.R) (hr : r ≠ 0) (h : (V.localize r hr).LogSections) :
    HasChart f P ρ η := by
  have hw (j) : (V.localize r hr).i ≫ g ≫ π₀ (.inr j) =
      atValue (affineValue (V.localize r hr) none j) ≫ ProjectiveLine.chart := by
    change (restrictChart r ≫ V.i) ≫ g ≫ π₀ (.inr j) =
      atValue (algebraMap V.R (Localization.Away r) (V.u (.inr j))) ≫ ProjectiveLine.chart
    rw [Category.assoc,hz,← Category.assoc]
    exact congrArg (· ≫ ProjectiveLine.chart)
      (atValue_map (algebraMap V.R (Localization.Away r)) (V.u (.inr j)))
  obtain ⟨_,H,hH,d,_,_,_,hbig,hi⟩ := (τ.localize r hr).target_bundle setup A u hu hj g hb ht hw
  obtain ⟨B,E,hB,hE,m,b,e,h₀,h₁,S,hS,t,w,z,C,M,N,hM,h⟩ := h
  exact (V.localize r hr).to_chart setup
    (.mk B E H hB hE hH hbig m b e d h₀ h₁ hi S hS t w z C M N hM h)

end OverBase
end RPH.ModelHeight
