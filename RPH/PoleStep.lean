module

public import RPH.PoleStepChart

@[expose] public section


/-! The local inequalities through the actual pole divisor, on the
same model at every good place and before any power is taken. -/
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

variable (setup : Setup)
variable (N : Arithmetic V.π)
local notation "𝓘ξ" => sheaf (V.fieldPoint ≫ N.j) η

def PoleOutside (D : V.Correction M F n e) (m : ℕ) (U : Finset (FinitePlace K)) : Prop :=
  ∀ (r : V.R) (hr : r ≠ 0),
    let Z := V.localize r hr
    ∀ y : Z.R →ₐ[K] K,
      let x : Pt V.π K := chartPoint Z.i Z.hi y
      let t := valOf D.d.b (V.fromFamily M D.G D.j) x.val trivial
      ∀ (hu : supp x.val ∈ R.U) (hw : supp x.val ∈ S.U), t ≠ 0 →
        (∀ v ∉ U, ∀ i, v (y (Z.u i)) ≤ 1) → ∀ v ∉ U,
        let hp := (N.extension setup x v).choose_spec
        let a := size hp 𝓘ξ
        let heightξ := localHeight setup 𝓘ξ x v
        CartierAt 𝓘ξ (supp (N.extension setup x v).choose) ∧
        Steps d b D.d x (R.value d x hu) (S.value b x hw) t v m (y Z.ξ) a ∧
        0 < a ∧ Real.posLog (v (y Z.ξ)) ≤ heightξ ∧
        heightξ ≤ m * (d.finite x (R.value d x hu) v + b.finite x (S.value b x hw) v) +
          D.d.finite x t v

omit [Algebra K E] [Algebra E Ω] [Algebra K Ω] in
theorem PoleOutside.outside {U : Finset (FinitePlace K)}
    (h : PoleOutside d b R S setup N D m U) : Outside d b R S D m U := by
  intro r hr Z y x t hu hw ht hy v hv
  exact (h r hr y hu hw ht hy v hv).2.1.regular

set_option maxHeartbeats 1700000 in
theorem outside_poles (hreg : RegularFactorial)
    (hσ : Compatible V σ) (hc : ∀ y, (L y).embed = fromStalk σ y)
    (h : RegularPair d b R S L) (hd : V.IntegralFamily M D.G D.d)
    (T : Finset (CorrectedChart L σ D m)) (hT : ∀ y : V.X, ∃ W ∈ T, y ∈ W.P.U) :
    ∃ U : Finset (FinitePlace K), Weighted.Admissible f U ∧ Outside d b R S D m U ∧
      ∃ N : Arithmetic V.π, IsEffectiveCartier (sheaf V.fieldPoint η) ∧
        (∀ y : V.X, idealAt (sheaf V.fieldPoint η) y = den (fromStalk σ y) η) ∧
        sheaf V.fieldPoint η = (sheaf (V.fieldPoint ≫ N.j) η).comap N.j ∧
        PoleOutside d b R S setup N D m U := by
  obtain ⟨N,g,i,q,hg,hi,hq⟩ := common_model d b V.q
  obtain ⟨W,hW⟩ := matches_poles d b R S N g hg i hi setup hσ hc h q hq T hT
  obtain ⟨F,hF⟩ := good_model N hσ hreg
  obtain ⟨U,hU⟩ := Weighted.admissible_exists f
  have hall : PoleOutside d b R S setup N D m (U ∪ (W ∪ F)) := by
    intro r hr Z y x t hu hw ht hy v hv
    let p := (N.extension setup x v).choose
    have hp : N.Extends x v p := (N.extension setup x v).choose_spec
    have hz := Z.interior_centre N q hq y v (hy v hv) p hp
    obtain ⟨hw',hf⟩ := Finset.notMem_union.mp (Finset.notMem_union.mp hv).2
    obtain ⟨A,_,ha⟩ := hW v hw' x p hp hz
    have hcart := hF v hf x p hp
    have hsteps := A.pole_steps d b R S N setup hσ hd r hr y hu hw ht v p hp hcart ha
    have hH := (setup.line _).iso _ _ d.m.ident ((setup.line _).pull _ _ d.m.line)
    have hB := (setup.line _).iso _ _ b.m.ident ((setup.line _).pull _ _ b.m.line)
    have hA := (setup.line _).pull M.j _ D.G.line
    exact ⟨hcart,hsteps,hsteps.logs setup hH hB hA (R.nonzero d setup x hu)
      (S.nonzero b setup x hw) ht (size_le hp _)⟩
  exact ⟨_,Weighted.admissible_mono f hU Finset.subset_union_left,
    hall.outside d b R S setup N,N,cartier hσ hreg,generic_stalk hσ,restriction hσ N,hall⟩

end Cover
end RPH.ModelHeight
