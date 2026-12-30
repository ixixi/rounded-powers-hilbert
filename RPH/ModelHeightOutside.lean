module

public import RPH.ModelHeightMatched
public import RPH.ModelHeightCommon

@[expose] public section


/-! Uniform finite-place pole comparison on every smaller affine chart. -/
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

def Outside (D : V.Correction M F n e) (m : ℕ) (U : Finset (FinitePlace K)) : Prop :=
  ∀ (r : V.R) (hr : r ≠ 0),
    let Z := V.localize r hr
    ∀ (y : Z.R →ₐ[K] K),
      let x : Pt V.π K := chartPoint Z.i Z.hi y
      let t := valOf D.d.b (V.fromFamily M D.G D.j) x.val trivial
      ∀ (hu : supp x.val ∈ R.U) (hw : supp x.val ∈ S.U), t ≠ 0 →
        (∀ v ∉ U, ∀ i, v (y (Z.u i)) ≤ 1) →
        RegularAt d b D.d x (R.value d x hu) (S.value b x hw) t U m (y Z.ξ)

set_option maxHeartbeats 1000000 in
theorem outside (setup : Setup) (hσ : Compatible V σ) (hc : ∀ y, (L y).embed = fromStalk σ y)
    (h : RegularPair d b R S L) (hd : V.IntegralFamily M D.G D.d)
    (T : Finset (CorrectedChart L σ D m)) (hT : ∀ y : V.X, ∃ W ∈ T, y ∈ W.P.U) :
    ∃ U : Finset (FinitePlace K), Weighted.Admissible f U ∧ Outside d b R S D m U := by
  obtain ⟨N,g,i,q,hg,hi,hq⟩ := common_model d b V.q
  obtain ⟨W,hW⟩ := matches_outside d b R S N g hg i hi setup hσ hc h q hq T hT
  obtain ⟨U,hU⟩ := Weighted.admissible_exists f
  refine ⟨U ∪ W,Weighted.admissible_mono f hU Finset.subset_union_left,?_⟩
  intro r hr Z y x t hu hw ht hy v hv
  obtain ⟨p,hp⟩ := N.extension setup x v
  have hz := Z.interior_centre N q hq y v (hy v hv) p hp
  obtain ⟨A,_,ha⟩ := hW v (Finset.notMem_union.mp hv).2 x p hp hz
  obtain ⟨u,z,hu',hz',hx,hx'⟩ := ha hu hw
  have hline := (setup.line _).pull M.j _ D.G.line
  obtain ⟨t',ht'⟩ := D.d.equation_exists x t setup hline ht v
  exact ⟨u,z,t',hu',hz',ht',A.cost r hr hσ hd y v (u*z) t' hx ht' hx'⟩

end RPH.ModelHeight.Cover
