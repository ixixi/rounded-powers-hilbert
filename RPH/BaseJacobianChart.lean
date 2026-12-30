module

public import RPH.BaseModel
public import RPH.BasePullStalk

@[expose] public section


/-! The untranslated chart, with its projective coordinate functions
pulled back along the specified morphism on actual stalks. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.LogForm RPH.Projection RPH.Laurent RPH.ProjectiveLine
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Base.ring Base.alg Base.ft Base.dom Base.integral Base.op Base.proper Base.sm
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral Cover.op Cover.proper Cover.sm
variable {K E Ω I : Type} [Field K] [Field E] [Field Ω] {ρ : K →+* E} {x : I → E}
    {B : Base ρ x} [NumberField K] {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K}
    {P : Split (f.W c) p l} [Algebra (RingOf E f.s l) Ω] {η : Ω} {V : Cover f P ρ η}
    {σ : V.X.functionField ≃+* Ω} (τ : OverBase V B)

def ChartTarget.PulledCoordinate {X : Scheme.{0}} (q : X ⟶ line) (y : X) (r : O y) : Prop :=
  ∃ h : q y ∈ openZero, q.stalkMap y (line.presheaf.germ openZero (q y) h coordZero) = r

theorem ChartTarget.pulled_coordinate (hσ : Compatible V σ) (q : V.X ⟶ line)
    (r : V.R) (hq : V.i ≫ q = atValue r ≫ RPH.ProjectiveLine.chart) (y : V.X)
    (hy : q y ∈ openZero) {z : O y} (hz : fromStalk σ y z = V.ι r) :
    PulledCoordinate q y z := by
  obtain ⟨h,he⟩ := generic_coordinate q r hq
  have : Nonempty (q ⁻¹ᵁ openZero) := ⟨⟨y,hy⟩⟩
  let _ := (fromStalk σ y).toAlgebra
  have := fraction_stalk σ y
  have hi : Function.Injective (fromStalk σ y) := IsFractionRing.injective _ _
  refine ⟨hy,hi ?_⟩
  rw [q.germ_stalkMap_apply,fromStalk_germ σ (U := q ⁻¹ᵁ openZero) (y := y) hy,hz]
  exact (hσ _ h _).trans he

namespace OverBase
local notation "T" => ChartTarget.space B.X f.s l
local notation "π₀" => ChartTarget.coord B.X f.s l
local notation "D₀" => ChartTarget.D B.X f.s l

def ZeroChart (g : V.X ⟶ T) : Prop :=
  g ≫ prod.fst = τ.proj ∧
  (∀ a, g ≫ π₀ (.inl a) = V.q (.inl (a,true))) ∧
  (∀ j, V.i ≫ g ≫ π₀ (.inr j) = atValue (V.u (.inr j)) ≫ RPH.ProjectiveLine.chart) ∧
  (V.D.support : Set V.X) = g ⁻¹' ((D₀).support : Set T)

theorem zero_chart : ∃ g : V.X ⟶ T, τ.ZeroChart g := by
  obtain ⟨G,hG⟩ := τ.charts
  obtain ⟨hb,_,ht,hz,hd,_⟩ := hG none
  exact ⟨G none,hb,ht,hz,hd⟩

set_option maxHeartbeats 800000 in
theorem zero_coordinates (hσ : Compatible V σ) {g : V.X ⟶ T} (hg : τ.ZeroChart g)
    (y : V.X) (hy : y ∉ V.D.support) :
    ∃ (t : Fin f.s → (O y)ˣ) (z : Fin l → O y),
      (∀ i, ChartTarget.PulledCoordinate (g ≫ π₀ (.inl i)) y (t i)) ∧
      (∀ i, ChartTarget.PulledCoordinate (g ≫ π₀ (.inr i)) y (z i)) ∧
      torusIn E Ω l = (fun i => fromStalk σ y (t i)) ∧
      affineIn E Ω f.s = fromStalk σ y ∘ z := by
  obtain ⟨_,ht,hz,hd⟩ := hg
  have h : g y ∉ ChartTarget.boundary B.X f.s l := by
    rw [← ChartTarget.support]
    exact fun he => hy (show y ∈ (V.D.support : Set V.X) by rw [hd]; exact he)
  obtain ⟨t,ht'⟩ := original_units σ hσ y hy
  choose z hz' using fun i => original_regular σ hσ (.inr i) y hy
  refine ⟨t,z,?_,?_,ht',?_⟩
  · intro i
    have h₀ : π₀ (.inl i) (g y) ∈
        Proj.basicOpen (grade 1) (RPH.ProjectiveLine.pivot 1 * other) := by
      by_contra hn
      exact h (Or.inl ⟨i,hn⟩)
    rw [Proj.basicOpen_mul] at h₀
    apply ChartTarget.pulled_coordinate hσ _ (V.u (.inl (i,true))) _ y h₀.1
    · exact (congrFun ht' i).symm.trans (V.hu (.inl (i,true))).symm
    rw [ht]; exact V.hq _
  · intro i
    apply ChartTarget.pulled_coordinate hσ _ _ (hz i) y _ (hz' i)
    by_contra hn
    exact h (Or.inr ⟨i,hn⟩)
  funext i
  exact ((hz' i).trans (V.hu (.inr i))).symm

end OverBase
end RPH.ModelHeight
