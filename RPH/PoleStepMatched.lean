module

public import RPH.PoleStepLift

@[expose] public section


/-! Extend the matches of the logarithmic and correction frames to
include the pole ideal at the same centre of reduction. -/
noncomputable section
open Filter Topology NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.ModelHeight RPH.ModelHeight.Fibre RPH.Projection RPH.Laurent RPH.LogForm
open RPH.DivisorOrder RPH.Series
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

namespace Cover
open Pole
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper Family.ft
variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    {σ : V.X.functionField ≃+* Ω}
variable [Algebra K E] [Algebra E Ω] [Algebra K Ω]
    {M : Arithmetic V.π} {F : Family (V.i ≫ M.j) V.ι}
    {L : ∀ y, LocalData V y} {n : ℕ} {e : E} {D : V.Correction M F n e} {m : ℕ}
    {H B : V.X.Modules} (d : Metric V.π H) (b : Metric V.π B)
    (R : RationalFrame (V := V) (H := H)) (S : RationalFrame (V := V) (H := B))
attribute [local instance] PoleChart.inhabited
local notation "valOf" => OAI.NumberTheory.Vojta.value

variable (N : Arithmetic V.π)
local notation "𝓘ξ" => sheaf (V.fieldPoint ≫ N.j) η
variable (g : N.Y ⟶ d.m.Y) (hg : N.j ≫ g = d.m.j)
    (i : N.Y ⟶ b.m.Y) (hi : N.j ≫ i = b.m.j)
    (setup : Setup) (hσ : Compatible V σ) (hc : ∀ y, (L y).embed = fromStalk σ y)
    (h : RegularPair d b R S L)

local notation "j₀" => RPH.ProjectiveLine.chart
attribute [local instance] RPH.ProjectiveLine.chart_open

def PoleMatch (A : CorrectedChart L σ D m) {x : Pt V.π K} {v : FinitePlace K}
    {y : sp (Ov v.maximalIdeal) ⟶ N.Y} (hy : N.Extends x v y) : Prop :=
  Matched d b R S A x v ∧
    ∀ hx : supp x.val ∈ A.P.U,
      v (scalar (evalAt x.val) A.P.U hx
        (A.w ^ m * A.A.coeff D.j * A.P.δ ^ m)) ≤ size hy 𝓘ξ

include hg hi setup hσ hc h in
set_option maxHeartbeats 1100000 in
theorem matches_poles (q : Index f.s l → (N.Y ⟶ RPH.ProjectiveLine.line))
    (hq : ∀ j, N.j ≫ q j = V.q j)
    (T : Finset (CorrectedChart L σ D m)) (hT : ∀ y : V.X, ∃ W ∈ T, y ∈ W.P.U) :
    ∃ F : Finset (FinitePlace K), ∀ v ∉ F, ∀ (x : Pt V.π K) (y : sp (Ov v.maximalIdeal) ⟶ N.Y)
      (hy : N.Extends x v y), supp y ∈ commonOpen q (fun _ => j₀) →
      ∃ A ∈ T, PoleMatch d b R S N A hy := by
  let P (U : N.Y.Opens) := ∀ (x : Pt V.π K) (v : FinitePlace K) (y : sp (Ov v.maximalIdeal) ⟶ N.Y)
    (hy : N.Extends x v y), supp y ∈ U → ∃ A ∈ T, PoleMatch d b R S N A hy
  let W : Set N.Y := ⋃ U : {U : N.Y.Opens // P U}, (U.val : Set N.Y)
  have hW : IsOpen W := isOpen_iUnion (fun U => U.val.isOpen)
  have hall (a : V.X) (ha : N.j a ∈ commonOpen q (fun _ => j₀)) : N.j a ∈ W := by
    obtain ⟨A,ha',hm⟩ := hT a
    obtain ⟨U,hU,H⟩ := A.match_near d b R S N g hg i hi setup hσ hc h a
      ((V.interior_iff N q hq a).mp ha) hm
    obtain ⟨Q,hQ,H'⟩ := bound_near N hσ hm _ A.q A.hq
    have hP : P (U ⊓ Q) := fun x v y hy hz => ⟨A,ha',H x v y hy hz.1,H' x v y hy hz.2⟩
    exact Set.mem_iUnion.mpr ⟨⟨_,hP⟩,hU,hQ⟩
  obtain ⟨F,hF⟩ := N.good_centres _ W (open_common q _) hW hall
  refine ⟨F,fun v hv x y hy h => ?_⟩
  obtain ⟨U,hU⟩ := Set.mem_iUnion.mp (hF v hv x y hy h)
  exact U.property x v y hy hU

end Cover
end RPH.ModelHeight
