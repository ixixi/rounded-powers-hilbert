module

public import RPH.SimplePrimePair

@[expose] public section


/-! Match both sections in arithmetic frames around a single reduction. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.ModelHeight RPH.ModelHeight.Fibre RPH.Projection RPH.Laurent RPH.LogForm
open RPH.DivisorOrder RPH.Series
open scoped Classical
open RPH.ModelHeight.Cover
namespace RPH.SimplePrime
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper Family.ft
variable {K E Ω α : Type} [Field K] [NumberField K] [Field E] [Field Ω] [Fintype α]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {V : Cover f P ρ η}
    [Algebra K E] [Algebra E Ω] [Algebra K Ω]
    {M : Arithmetic V.π} {F : ModelHeight.Family (V.i ≫ M.j) V.ι}
    (L : ∀ y, LocalData V y) (σ : V.X.functionField ≃+* Ω)

attribute [local instance] PoleChart.inhabited

variable {n : ℕ} {e : E} (D : V.Correction M F n e) (m : ℕ)

variable {L σ D m} {Y : Extra V} (A : CorrectedTwin L σ Y D m)
local notation "valOf" => OAI.NumberTheory.Vojta.value

variable {H B : V.X.Modules} (d : Metric V.π H) (b : Metric V.π B)
    (R : RationalFrame (V := V) (H := H)) (S : RationalFrame (V := V) (H := B))

variable (d' : Metric V.π (logCanonicalBundle V.π Y.D))
    (R' : RationalFrame (V := V) (H := logCanonicalBundle V.π Y.D))

def TwinMatched (A : CorrectedTwin L σ Y D m) (x : Pt V.π K) (v : FinitePlace K) : Prop :=
  ∀ (hr : supp x.val ∈ R.U) (hr₁ : supp x.val ∈ R'.U) (hs : supp x.val ∈ S.U), ∃ (u u₁ z : K),
    d.Equation x (R.value d x hr) v u ∧ d'.Equation x (R'.value d' x hr₁) v u₁ ∧
    b.Equation x (S.value b x hs) v z ∧
    ∃ h : supp x.val ∈ A.P.U,
      let φ := scalar (evalAt x.val) A.P.U h
      v (φ A.w) ≤ 1 ∧ v (φ A.q) ≤ 1 ∧ v (φ A.P.δ) = 1 ∧ v (u*z) ≤ v (φ A.w) ∧
      v (φ A.δ) ≤ 1 ∧ v (u₁*z) ≤ v (φ A.δ)

variable (N : Arithmetic V.π)
    (g : N.Y ⟶ d.m.Y) (hg : N.j ≫ g = d.m.j)
    (g' : N.Y ⟶ d'.m.Y) (hg' : N.j ≫ g' = d'.m.j)
    (i : N.Y ⟶ b.m.Y) (hi : N.j ≫ i = b.m.j)
    (setup : Setup) (hσ : Compatible V σ) (hc : ∀ y, (L y).embed = fromStalk σ y)
    (h : RegularPair d b R S L)
    (h' : EnlargedPair σ Y.D d' b R' S L)
include hg hg' hi setup hσ hc h h'

set_option maxHeartbeats 1300000 in
theorem CorrectedTwin.match_near (a : V.X) (ha : a ∉ V.D.support) (hm : a ∈ A.P.U) :
    ∃ U : N.Y.Opens, N.j a ∈ U ∧
      ∀ (x : Pt V.π K) (v : FinitePlace K) (y : sp (Ov v.maximalIdeal) ⟶ N.Y),
        N.Extends x v y → supp y ∈ U → TwinMatched d b R S d' R' A x v := by
  obtain ⟨G,hG,U,hu,h₁⟩ := equation_near d N setup g hg a
  obtain ⟨G',hG',U',hu',h₁'⟩ := equation_near d' N setup g' hg' a
  obtain ⟨I,hI,W,hw,h₂⟩ := equation_near b N setup i hi a
  obtain ⟨T,ht,ht',c,hf⟩ := A.factor d b R S hc h a ha hm U W hu hw
  obtain ⟨T',ht₁,ht₁',c',hf'⟩ := A.factor_new b S d' R' setup hc h' a ha hm U' W hu' hw
  obtain ⟨C,hC,h₃⟩ := N.integral_near ht c
  obtain ⟨C',hC',h₃'⟩ := N.integral_near ht₁ c'
  obtain ⟨J,hJ,h₄⟩ := N.integral_near hm A.w
  obtain ⟨Q,hQ,h₅⟩ := N.integral_near hm A.q
  obtain ⟨B,hB,h₆⟩ := N.unit_near hm A.P.δ (boundary_unit V.D _ hm (A.P.hd _ hm) ha)
  obtain ⟨B',hB',h₇⟩ := N.integral_near hm A.δ
  refine ⟨(G ⊓ G' ⊓ I) ⊓ (C ⊓ C' ⊓ J) ⊓ (Q ⊓ B ⊓ B'),
    ⟨⟨⟨⟨hG,hG'⟩,hI⟩,⟨⟨hC,hC'⟩,hJ⟩⟩,⟨hQ,hB⟩,hB'⟩,?_⟩
  intro x v y hy hz hr hr₁ hs
  obtain ⟨hU,hu₀⟩ := h₁ x v y hy hz.1.1.1.1
  obtain ⟨hU',hu₁⟩ := h₁' x v y hy hz.1.1.1.2
  obtain ⟨hW,hw'⟩ := h₂ x v y hy hz.1.1.2
  obtain ⟨hT,hc'⟩ := h₃ x v y hy hz.1.2.1.1
  obtain ⟨hT',hc₁⟩ := h₃' x v y hy hz.1.2.1.2
  obtain ⟨hA,hj'⟩ := h₄ x v y hy hz.1.2.2
  obtain ⟨_,hq'⟩ := h₅ x v y hy hz.2.1.1
  obtain ⟨_,hb'⟩ := h₆ x v y hy hz.2.1.2
  obtain ⟨_,hb₁⟩ := h₇ x v y hy hz.2.2
  refine ⟨_,_,_,hu₀ _,hu₁ _,hw' _,hA,hj',hq',hb',?_,hb₁,?_⟩
  · rw [A.pair_value d b R S hσ setup U W T c A.w hf x hr hs hU hW hA hT,map_mul]
    exact mul_le_of_le_one_right (v.val.nonneg _) hc'
  · rw [A.pair_value d' b R' S hσ setup U' W T' c' A.δ hf' x hr₁ hs hU' hW hA hT',map_mul]
    exact mul_le_of_le_one_right (v.val.nonneg _) hc₁

local notation "j₀" => RPH.ProjectiveLine.chart

attribute [local instance] RPH.ProjectiveLine.chart_open

theorem matches_twin (q : Index f.s l → (N.Y ⟶ RPH.ProjectiveLine.line))
    (hq : ∀ j, N.j ≫ q j = V.q j)
    (hT : ∀ y : V.X, ∃ W : CorrectedTwin L σ Y D m, y ∈ W.P.U) :
    ∃ F : Finset (FinitePlace K), ∀ v ∉ F, ∀ (x : Pt V.π K) (y : sp (Ov v.maximalIdeal) ⟶ N.Y),
      N.Extends x v y → supp y ∈ commonOpen q (fun _ => j₀) →
      ∃ A : CorrectedTwin L σ Y D m, TwinMatched d b R S d' R' A x v := by
  let P (U : N.Y.Opens) := ∀ (x : Pt V.π K) (v : FinitePlace K) (y : sp (Ov v.maximalIdeal) ⟶ N.Y),
    N.Extends x v y → supp y ∈ U → ∃ A : CorrectedTwin L σ Y D m, TwinMatched d b R S d' R' A x v
  let W : Set N.Y := ⋃ U : {U : N.Y.Opens // P U}, (U.val : Set N.Y)
  have hW : IsOpen W := isOpen_iUnion (fun U => U.val.isOpen)
  have hall (a : V.X) (ha : N.j a ∈ commonOpen q (fun _ => j₀)) : N.j a ∈ W := by
    obtain ⟨A,hm⟩ := hT a
    obtain ⟨U,hU,H⟩ := A.match_near d b R S d' R' N g hg g' hg' i hi setup hσ hc h h' a
      ((V.interior_iff N q hq a).mp ha) hm
    have hP : P U := fun x v y hy hz => ⟨A,H x v y hy hz⟩
    exact Set.mem_iUnion.mpr ⟨⟨U,hP⟩,hU⟩
  obtain ⟨F,hF⟩ := N.good_centres _ W (open_common q _) hW hall
  refine ⟨F,fun v hv x y hy h => ?_⟩
  obtain ⟨U,hU⟩ := Set.mem_iUnion.mp (hF v hv x y hy h)
  exact U.property x v y hy hU

end RPH.SimplePrime
