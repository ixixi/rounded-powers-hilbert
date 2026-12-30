module

public import RPH.SimplePrimeCost

@[expose] public section


/-! A single set of exceptional places works on all smaller charts. -/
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

def TwinOutside (D : V.Correction M F n e) (m : ℕ) (U : Finset (FinitePlace K)) : Prop :=
  ∀ (r : V.R) (hr : r ≠ 0),
    let Z := V.localize r hr
    ∀ (y : Z.R →ₐ[K] K),
      let x : Pt V.π K := chartPoint Z.i Z.hi y
      let t := valOf D.d.b (V.fromFamily M D.G D.j) x.val trivial
      ∀ (hu : supp x.val ∈ R.U) (hu' : supp x.val ∈ R'.U) (hw : supp x.val ∈ S.U), t ≠ 0 →
        (∀ v ∉ U, ∀ i, v (y (Z.u i)) ≤ 1) →
        TwinRegularAt d d' b D.d x (R.value d x hu) (R'.value d' x hu') (S.value b x hw) t U m (y Z.ξ)

set_option maxHeartbeats 1000000 in
theorem outside_twin (setup : Setup) (hσ : Compatible V σ) (hc : ∀ y, (L y).embed = fromStalk σ y)
    (h : RegularPair d b R S L) (hd : V.IntegralFamily M D.G D.d)
    (h' : EnlargedPair σ Y.D d' b R' S L)
    (hT : ∀ y : V.X, ∃ W : CorrectedTwin L σ Y D m, y ∈ W.P.U)
    (S₀ : Finset (FinitePlace K)) :
    ∃ U : Finset (FinitePlace K), S₀ ⊆ U ∧ Weighted.Admissible f U ∧
      TwinOutside d b R S d' R' D m U := by
  obtain ⟨N,g,g',i,q,hg,hg',hi,hq⟩ := common_three d d' b V.q
  obtain ⟨W,hW⟩ := matches_twin d b R S d' R' N g hg g' hg' i hi setup hσ hc h h' q hq hT
  obtain ⟨U,hU⟩ := Weighted.admissible_exists f
  refine ⟨(U ∪ W) ∪ S₀,Finset.subset_union_right,Weighted.admissible_mono f hU
    (Finset.subset_union_left.trans Finset.subset_union_left),?_⟩
  intro r hr Z y x t hu hu₁ hw ht hy v hv
  obtain ⟨p,hp⟩ := N.extension setup x v
  have hz := Z.interior_centre N q hq y v (hy v hv) p hp
  obtain ⟨A,ha⟩ := hW v (Finset.notMem_union.mp (Finset.notMem_union.mp hv).1).2 x p hp hz
  obtain ⟨u,u₁,z,hu',hu₁',hz',hx,hx'⟩ := ha hu hu₁ hw
  have hline := (setup.line _).pull M.j _ D.G.line
  obtain ⟨t',ht'⟩ := D.d.equation_exists x t setup hline ht v
  exact ⟨u,u₁,z,t',hu',hu₁',hz',ht',A.cost r hr hσ hd y v (u*z) (u₁*z) t' hx ht' hx'⟩

end RPH.SimplePrime
