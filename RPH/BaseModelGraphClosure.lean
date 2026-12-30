module

public import RPH.BaseModelNormalization
public import RPH.BaseModelSeparated

@[expose] public section


/-! The closure of the simultaneous graph is the scheme-theoretic
image of the covering field point in the product of the charts.
The morphism to its normalization in this field is proper and
dominant, and the original chart maps factor through it. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.Projection RPH.GenericLaurent RPH.Laurent RPH.Series RPH.LogForm
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Base.ring Base.alg Base.ft Base.dom Base.integral Base.op Base.proper
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral Cover.op
attribute [local instance] Cover.proper Cover.sm
variable {K E Ω I : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {x : I → E}

namespace Cover
variable (V : Cover f P ρ η)

theorem graph_closure {Z : Scheme.{0}} (p : V.X ⟶ Z) :
    let j := V.fieldPoint ≫ p
    ∃ q : V.X ⟶ j.image, q ≫ j.imageι = p ∧ V.fieldPoint ≫ q = j.toImage := by
  intro j
  have : IsDominant V.i := ⟨V.i.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have : IsDominant (spMap V.ι) := dominant V.inj
  have := IsSchemeTheoreticallyDominant.of_isDominant V.fieldPoint
  have h : j.imageι.ker ≤ p.ker := by
    rw [Scheme.Hom.imageι,Scheme.IdealSheafData.ker_subschemeι]
    unfold j
    rw [Scheme.Hom.ker_comp,V.fieldPoint.ker_eq_bot,Scheme.IdealSheafData.map_bot]
  let q := IsClosedImmersion.lift j.imageι p h
  have hq : q ≫ j.imageι = p := IsClosedImmersion.lift_fac _ _ _
  exact ⟨q,hq,by rw [← cancel_mono j.imageι,Category.assoc,hq,Scheme.Hom.toImage_imageι]⟩

theorem normalized_graph (hreg : RegularFactorial) {Z : Scheme.{0}} [Z.IsSeparated]
    (p : V.X ⟶ Z) (π : Z ⟶ sp K) (he : p ≫ π = V.π) :
    let j := V.fieldPoint ≫ p
    ∃ b : V.X ⟶ j.toImage.normalization,
      b ≫ j.toImage.fromNormalization ≫ j.imageι = p ∧
      V.fieldPoint ≫ b = j.toImage.toNormalization ∧ IsDominant b ∧ IsProper b := by
  intro j
  obtain ⟨q,hq,hj⟩ := V.graph_closure p
  have aux := V.factor_normalization hreg q
  dsimp only at aux
  rw [hj] at aux
  obtain ⟨b,hb,hb',hd⟩ := aux
  have hv : b ≫ j.toImage.fromNormalization ≫ j.imageι = p := by
    rw [← Category.assoc,hb,hq]
  refine ⟨b,hv,hb',hd,?_⟩
  have : IsProper (b ≫ (j.toImage.fromNormalization ≫ j.imageι) ≫ π) := by
    rw [← Category.assoc,hv,he]
    infer_instance
  exact IsProper.of_comp b ((j.toImage.fromNormalization ≫ j.imageι) ≫ π)

end Cover

namespace OverBase
variable {V : Cover f P ρ η} {B : Base ρ x} (τ : OverBase V B)
local notation "T" => ChartTarget.space B.X f.s l

/-- The index none always includes the untranslated chart, even for
an empty family of additional translates. -/
theorem simultaneous_normalization (hreg : RegularFactorial) (hD : V.D.radical = V.D)
    {S : Type} [Finite S] (v : S → RPH.Place K) :
    let t := fun _ : Option S => T
    ∃ g : Option S → (V.X ⟶ T),
      (∀ i, g i ≫ prod.fst = τ.proj ∧
        (∀ a, g i ≫ ChartTarget.coord B.X f.s l (.inl a) = V.q (.inl (a,true))) ∧
        (∀ j, V.i ≫ g i ≫ ChartTarget.coord B.X f.s l (.inr j) =
          atValue (affineValue V (i.map v) j) ≫ RPH.ProjectiveLine.chart) ∧
        V.D = ((ChartTarget.D B.X f.s l).comap (g i)).radical) ∧
      let j := V.fieldPoint ≫ Pi.lift (f := t) g
      ∃ b : V.X ⟶ j.toImage.normalization, IsDominant b ∧ IsProper b ∧
        V.fieldPoint ≫ b = j.toImage.toNormalization ∧
        ∀ i, b ≫ j.toImage.fromNormalization ≫ j.imageι ≫ Pi.π t i = g i := by
  intro t
  obtain ⟨w,hw⟩ := τ.reduced_charts hD
  let g (i : Option S) := w (i.map v)
  refine ⟨g,?_,?_⟩
  · intro i
    obtain ⟨hb,_,ht,hu,_,hr⟩ := hw (i.map v)
    exact ⟨hb,ht,hu,hr⟩
  have : B.X.IsSeparated := ChartTarget.separated_of B.π
  have : (T).IsSeparated := ChartTarget.separated _ _ _
  have : (∏ᶜ t).IsSeparated := ChartTarget.separated_power (T) (Option S)
  have he : Pi.lift (f := t) g ≫ Pi.π t none ≫ prod.fst ≫ B.π = V.π := by
    rw [← Category.assoc,Pi.lift_comp_π]
    exact (hw none).2.1
  obtain ⟨b,hb,hb',hd,hp⟩ := V.normalized_graph hreg _ _ he
  refine ⟨b,hd,hp,hb',fun i => ?_⟩
  rw [← Category.assoc,← Category.assoc,Category.assoc b _ _,hb,Pi.lift_comp_π]

end OverBase
end RPH.ModelHeight
