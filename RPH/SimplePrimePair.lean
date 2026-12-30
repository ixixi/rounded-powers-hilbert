module

public import RPH.SimplePrimeRefine
public import RPH.SimplePrimeThree
public import RPH.SimplePrimeRegular
public import RPH.LogDiff

@[expose] public section

/-! Compare the old rational section to the effective Jacobian and the new
section to the enlarged boundary, using the same frame on the base. -/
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

theorem CorrectedTwin.factor (hc : ∀ y, (L y).embed = fromStalk σ y)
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

theorem CorrectedTwin.pair_value (hσ : Compatible V σ) (setup : Setup)
    (U : RationalFrame (V := V) (H := H)) (W : RationalFrame (V := V) (H := B)) (T : V.X.Opens) [Nonempty T] (c : Γ(V.X,T)) (a : Γ(V.X,A.P.U))
    (hf : R.ratio U d * S.ratio W b = inField σ A.P.U a * inField σ T c)
    (x : Pt V.π K) (hr : supp x.val ∈ R.U) (hs : supp x.val ∈ S.U)
    (hu : supp x.val ∈ U.U) (hw : supp x.val ∈ W.U)
    (ha : supp x.val ∈ A.P.U) (ht : supp x.val ∈ T) :
    (R.value d x hr / U.value d x hu) * (S.value b x hs / W.value b x hw) =
      scalar (evalAt x.val) A.P.U ha a * scalar (evalAt x.val) T ht c := by
  obtain ⟨g,hg,hg'⟩ := R.ratio_germ U d setup hσ x hr hu
  obtain ⟨k,hk,hk'⟩ := S.ratio_germ W b setup hσ x hs hw
  have he : g * k = V.X.presheaf.germ A.P.U _ ha a * V.X.presheaf.germ T _ ht c := by
    let _ := (fromStalk σ (supp x.val)).toAlgebra
    have := fraction_stalk σ (supp x.val)
    apply IsFractionRing.injective (O (supp x.val)) Ω
    change fromStalk σ _ _ = fromStalk σ _ _
    rw [map_mul,map_mul,hg,hk,hf,fromStalk_germ,fromStalk_germ]
  rw [hg',hk',mul_div_cancel_right₀ _ (U.nonzero d setup x hu),
    mul_div_cancel_right₀ _ (W.nonzero b setup x hw),← map_mul,he,map_mul]
  rfl

variable (d' : Metric V.π (logCanonicalBundle V.π Y.D))
    (R' : RationalFrame (V := V) (H := logCanonicalBundle V.π Y.D))

theorem CorrectedTwin.factor_new (setup : Setup) (hc : ∀ y, (L y).embed = fromStalk σ y)
    (h : EnlargedPair σ Y.D d' b R' S L) (y : V.X) (hy : y ∉ V.D.support)
    (ha : y ∈ A.P.U) (U : RationalFrame (V := V) (H := logCanonicalBundle V.π Y.D))
    (W : RationalFrame (V := V) (H := B)) (hu : y ∈ U.U) (hw : y ∈ W.U) :
    ∃ (T : V.X.Opens) (_ : y ∈ T) (_ : Nonempty T) (c : Γ(V.X,T)),
      R'.ratio U d' * S.ratio W b = inField σ A.P.U A.δ * inField σ T c := by
  obtain ⟨u,he⟩ := h y U W hu hw _ _ (A.P.hd _ ha) (A.hd _ ha)
  obtain ⟨t,ht⟩ := boundary_unit V.D _ ha (A.P.hd _ ha) hy
  obtain ⟨z,hz⟩ := (L y).regular_zero
  obtain ⟨v,hv⟩ := infinity_units setup hy (L y)
  obtain ⟨T,hT,c,hc'⟩ := V.X.presheaf.exists_germ_eq
    (z * (↑(v⁻¹) : O y) * (u : O y) * (↑(t⁻¹) : O y))
  have : Nonempty T := ⟨⟨y,hT⟩⟩
  refine ⟨T,hT,this,c,?_⟩
  rw [← fromStalk_germ σ hT,hc',← fromStalk_germ σ ha A.δ,← hc]
  rw [← hc,← ht] at he
  have hJ : (L y).embed (z * (↑(v⁻¹) : O y)) = (L y).j := by
    rw [map_mul,hz,← hv,mul_assoc,← map_mul,Units.mul_inv,map_one,mul_one]
  rw [map_mul,map_mul,hJ,← mul_assoc,← mul_assoc,mul_comm _ (L y).j,← he,mul_assoc,← map_mul,
    Units.mul_inv,map_one,mul_one]

end RPH.SimplePrime
