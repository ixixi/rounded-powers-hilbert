module

public import RPH.ModelHeightJ

@[expose] public section


/-! The archimedean and finite exceptional-place estimate is computed
on the original affine chart before the auxiliary localization. -/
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

omit [Algebra K E] [Algebra E Ω] [Algebra K Ω] in
theorem scalar_factor (hσ : Compatible V σ) (setup : Setup)
    (U : RationalFrame (V := V) (H := H)) (W : RationalFrame (V := V) (H := B))
    (T : V.X.Opens) [Nonempty T] (z : Γ(V.X,T)) (r : V.R)
    (hf : R.ratio U d * S.ratio W b = inField σ T z * V.ι r)
    (y : V.R →ₐ[K] K) :
    let x := chartPoint V.i V.hi y
    ∀ (hr : supp x.val ∈ R.U) (hs : supp x.val ∈ S.U)
    (hu : supp x.val ∈ U.U) (hw : supp x.val ∈ W.U) (ht : supp x.val ∈ T),
    (R.value d x hr / U.value d x hu) * (S.value b x hs / W.value b x hw) =
      scalar (evalAt x.val) T ht z * y r := by
  intro x hr hs hu hw ht
  obtain ⟨g,hg,hg'⟩ := R.ratio_germ U d setup hσ x hr hu
  obtain ⟨k,hk,hk'⟩ := S.ratio_germ W b setup hσ x hs hw
  obtain ⟨Q,t,hi,hq⟩ := V.chart_value r
  have : Nonempty Q := ⟨⟨_,hi (supp (spMap V.ι))⟩⟩
  have heq : inField σ Q t = V.ι r :=
    (hσ Q (hi (supp (spMap V.ι))) t).trans (hq Ω V.ι)
  let p := (algebraMap K K).comp y.toRingHom
  have hp : supp x.val ∈ Q := hi (supp (spMap p))
  have he : g * k = V.X.presheaf.germ T _ ht z * V.X.presheaf.germ Q _ hp t := by
    let _ := (fromStalk σ (supp x.val)).toAlgebra
    have := fraction_stalk σ (supp x.val)
    apply IsFractionRing.injective (O (supp x.val)) Ω
    change fromStalk σ _ _ = fromStalk σ _ _
    rw [map_mul,map_mul,hg,hk,hf,fromStalk_germ,fromStalk_germ,heq]
  rw [hg',hk',mul_div_cancel_right₀ _ (U.nonzero d setup x hu),
    mul_div_cancel_right₀ _ (W.nonzero b setup x hw),← map_mul,he,map_mul]
  exact congrArg (_ * ·) (hq K p)

omit [NumberField K] in
theorem max_product {I : Type} [Fintype I] {u : I → K} (v : AbsoluteValue K ℝ) (T : Finset I) :
    v (∏ i ∈ T, u i) ≤ ∏ i, max 1 (v (u i)) := by
  rw [map_prod]
  calc
    _ ≤ ∏ i ∈ T, max 1 (v (u i)) := Finset.prod_le_prod₀ (fun i _ => v.nonneg _) (fun i _ => le_max_right _ _)
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _) (fun _ _ => zero_le_one.trans (le_max_left _ _))
      (fun _ _ _ => le_max_left _ _)

end RPH.ModelHeight.Cover
