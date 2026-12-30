module

public import RPH.ModelHeightRational
public import RPH.ModelHeightInterior

@[expose] public section


/-! Compare the two rational sections with the prescribed equation of the
logarithmic divisor in arbitrary local frames. -/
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

def RegularPair (L : ∀ y, LocalData V y) : Prop :=
  ∀ (y : V.X), y ∉ V.D.support → ∀ (U : RationalFrame (V := V) (H := H)) (W : RationalFrame (V := V) (H := B)),
    y ∈ U.U → y ∈ W.U →
    ∃ a : O y, R.ratio U d * S.ratio W b = (L y).zeroEquation * (L y).embed a

theorem CorrectedChart.factor (hc : ∀ y, (L y).embed = fromStalk σ y)
    (h : RegularPair d b R S L) (y : V.X) (hy : y ∉ V.D.support)
    (ha : y ∈ A.P.U) (U : RationalFrame (V := V) (H := H)) (W : RationalFrame (V := V) (H := B))
    (hu : y ∈ U.U) (hw : y ∈ W.U) :
    ∃ (T : V.X.Opens) (_ : y ∈ T) (_ : Nonempty T) (c : Γ(V.X,T)),
      R.ratio U d * S.ratio W b = inField σ A.P.U A.w * inField σ T c := by
  obtain ⟨z,hz⟩ := h y hy U W hu hw
  obtain ⟨u,he⟩ := A.P.he _ ha
  obtain ⟨T,ht,c,hc'⟩ := V.X.presheaf.exists_germ_eq (z * (↑(u⁻¹) : O y))
  have : Nonempty T := ⟨⟨y,ht⟩⟩
  refine ⟨T,ht,this,c,?_⟩
  rw [hz,A.hw,he,← fromStalk_germ σ ht,hc',← hc,mul_assoc,← map_mul]
  rw [mul_comm z,← mul_assoc,Units.mul_inv,one_mul]

theorem CorrectedChart.pair_value (hσ : Compatible V σ) (setup : Setup)
    (U : RationalFrame (V := V) (H := H)) (W : RationalFrame (V := V) (H := B)) (T : V.X.Opens) [Nonempty T] (c : Γ(V.X,T))
    (hf : R.ratio U d * S.ratio W b = inField σ A.P.U A.w * inField σ T c)
    (x : Pt V.π K) (hr : supp x.val ∈ R.U) (hs : supp x.val ∈ S.U)
    (hu : supp x.val ∈ U.U) (hw : supp x.val ∈ W.U)
    (ha : supp x.val ∈ A.P.U) (ht : supp x.val ∈ T) :
    (R.value d x hr / U.value d x hu) * (S.value b x hs / W.value b x hw) =
      scalar (evalAt x.val) A.P.U ha A.w * scalar (evalAt x.val) T ht c := by
  obtain ⟨g,hg,hg'⟩ := R.ratio_germ U d setup hσ x hr hu
  obtain ⟨k,hk,hk'⟩ := S.ratio_germ W b setup hσ x hs hw
  have he : g * k = V.X.presheaf.germ A.P.U _ ha A.w * V.X.presheaf.germ T _ ht c := by
    let _ := (fromStalk σ (supp x.val)).toAlgebra
    have := fraction_stalk σ (supp x.val)
    apply IsFractionRing.injective (O (supp x.val)) Ω
    change fromStalk σ _ _ = fromStalk σ _ _
    rw [map_mul,map_mul,hg,hk,hf,fromStalk_germ,fromStalk_germ]
  rw [hg',hk',mul_div_cancel_right₀ _ (U.nonzero d setup x hu),
    mul_div_cancel_right₀ _ (W.nonzero b setup x hw),← map_mul,he,map_mul]
  rfl

end RPH.ModelHeight.Cover
