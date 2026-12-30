module

public import RPH.ModelHeightPair
public import RPH.ModelHeightOver

@[expose] public section


/-! The same arithmetic neighbourhood controls both integral equations,
the regular correction and the reduced boundary. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.ModelHeight RPH.ModelHeight.Fibre RPH.Projection RPH.Laurent RPH.LogForm
open RPH.DivisorOrder RPH.Series
open scoped Classical
namespace RPH.ModelHeight.Cover
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper Family.ft
variable {K E Ω α : Type} [Field K] [NumberField K] [Field E] [Field Ω] [Fintype α]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    [Algebra K E] [Algebra E Ω] [Algebra K Ω]
    {M : Arithmetic V.π} {F : Family (V.i ≫ M.j) V.ι}
    (L : ∀ y, LocalData V y) (σ : V.X.functionField ≃+* Ω)

attribute [local instance] PoleChart.inhabited

variable {n : ℕ} {e : E} (D : V.Correction M F n e) (m : ℕ)

variable {L σ D m} (A : CorrectedChart L σ D m)
local notation "valOf" => OAI.NumberTheory.Vojta.value

variable {H B : V.X.Modules} (d : Metric V.π H) (b : Metric V.π B)
    (R : RationalFrame (V := V) (H := H)) (S : RationalFrame (V := V) (H := B))

def Matched (A : CorrectedChart L σ D m) (x : Pt V.π K) (v : FinitePlace K) : Prop :=
  ∀ (hr : supp x.val ∈ R.U) (hs : supp x.val ∈ S.U), ∃ (u z : K),
    d.Equation x (R.value d x hr) v u ∧ b.Equation x (S.value b x hs) v z ∧
    ∃ h : supp x.val ∈ A.P.U,
      let φ := scalar (evalAt x.val) A.P.U h
      v (φ A.w) ≤ 1 ∧ v (φ A.q) ≤ 1 ∧ v (φ A.P.δ) = 1 ∧ v (u*z) ≤ v (φ A.w)

variable (N : Arithmetic V.π)
    (g : N.Y ⟶ d.m.Y) (hg : N.j ≫ g = d.m.j)
    (i : N.Y ⟶ b.m.Y) (hi : N.j ≫ i = b.m.j)
    (setup : Setup) (hσ : Compatible V σ) (hc : ∀ y, (L y).embed = fromStalk σ y)
    (h : RegularPair d b R S L)
include hg hi setup hσ hc h

set_option maxHeartbeats 800000 in
theorem CorrectedChart.match_near (a : V.X) (ha : a ∉ V.D.support) (hm : a ∈ A.P.U) :
    ∃ U : N.Y.Opens, N.j a ∈ U ∧
      ∀ (x : Pt V.π K) (v : FinitePlace K) (y : sp (Ov v.maximalIdeal) ⟶ N.Y),
        N.Extends x v y → supp y ∈ U → Matched d b R S A x v := by
  obtain ⟨G,hG,U,hu,h₁⟩ := equation_near d N setup g hg a
  obtain ⟨I,hI,W,hw,h₂⟩ := equation_near b N setup i hi a
  obtain ⟨T,ht,ht',c,hf⟩ := A.factor d b R S hc h a ha hm U W hu hw
  obtain ⟨C,hC,h₃⟩ := N.integral_near ht c
  obtain ⟨J,hJ,h₄⟩ := N.integral_near hm A.w
  obtain ⟨Q,hQ,h₅⟩ := N.integral_near hm A.q
  obtain ⟨B,hB,h₆⟩ := N.unit_near hm A.P.δ (boundary_unit V.D _ hm (A.P.hd _ hm) ha)
  refine ⟨G ⊓ I ⊓ C ⊓ J ⊓ Q ⊓ B,⟨⟨⟨⟨⟨hG,hI⟩,hC⟩,hJ⟩,hQ⟩,hB⟩,?_⟩
  intro x v y hy hz hr hs
  obtain ⟨hU,hu'⟩ := h₁ x v y hy hz.1.1.1.1.1
  obtain ⟨hW,hw'⟩ := h₂ x v y hy hz.1.1.1.1.2
  obtain ⟨hT,hc'⟩ := h₃ x v y hy hz.1.1.1.2
  obtain ⟨hA,hj'⟩ := h₄ x v y hy hz.1.1.2
  obtain ⟨_,hq'⟩ := h₅ x v y hy hz.1.2
  obtain ⟨_,hb'⟩ := h₆ x v y hy hz.2
  refine ⟨_,_,hu' _,hw' _,hA,hj',hq',hb',?_⟩
  rw [A.pair_value d b R S hσ setup U W T c hf x hr hs hU hW hA hT,map_mul]
  exact mul_le_of_le_one_right (v.val.nonneg _) hc'

local notation "j₀" => RPH.ProjectiveLine.chart

attribute [local instance] RPH.ProjectiveLine.chart_open

theorem matches_outside (q : Index f.s l → (N.Y ⟶ RPH.ProjectiveLine.line))
    (hq : ∀ j, N.j ≫ q j = V.q j)
    (T : Finset (CorrectedChart L σ D m)) (hT : ∀ y : V.X, ∃ W ∈ T, y ∈ W.P.U) :
    ∃ F : Finset (FinitePlace K), ∀ v ∉ F, ∀ (x : Pt V.π K) (y : sp (Ov v.maximalIdeal) ⟶ N.Y),
      N.Extends x v y → supp y ∈ commonOpen q (fun _ => j₀) →
      ∃ A ∈ T, Matched d b R S A x v := by
  let P (U : N.Y.Opens) := ∀ (x : Pt V.π K) (v : FinitePlace K) (y : sp (Ov v.maximalIdeal) ⟶ N.Y),
    N.Extends x v y → supp y ∈ U → ∃ A ∈ T, Matched d b R S A x v
  let W : Set N.Y := ⋃ U : {U : N.Y.Opens // P U}, (U.val : Set N.Y)
  have hW : IsOpen W := isOpen_iUnion (fun U => U.val.isOpen)
  have hall (a : V.X) (ha : N.j a ∈ commonOpen q (fun _ => j₀)) : N.j a ∈ W := by
    obtain ⟨A,ha',hm⟩ := hT a
    obtain ⟨U,hU,H⟩ := A.match_near d b R S N g hg i hi setup hσ hc h a
      ((V.interior_iff N q hq a).mp ha) hm
    have hP : P U := fun x v y hy hz => ⟨A,ha',H x v y hy hz⟩
    exact Set.mem_iUnion.mpr ⟨⟨U,hP⟩,hU⟩
  obtain ⟨F,hF⟩ := N.good_centres _ W (open_common q _) hW hall
  refine ⟨F,fun v hv x y hy h => ?_⟩
  obtain ⟨U,hU⟩ := Set.mem_iUnion.mp (hF v hv x y hy h)
  exact U.property x v y hy hU

end RPH.ModelHeight.Cover
