module

public import RPH.BaseModelResolution

@[expose] public section


/-! A projective resolution of the normalized simultaneous graph,
with the boundary pulled back from any chosen compactification. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.Projection RPH.GenericLaurent RPH.Laurent RPH.Series RPH.LogForm
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Base.ring Base.alg Base.ft Base.dom Base.integral Base.op Base.proper
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral Cover.op
attribute [local instance] Cover.proper Cover.sm

theorem reduced_pull {X Y : Scheme.{0}} (D : Y.IdealSheafData) (p : X ⟶ Y) :
    (D.comap p).radical = vanishing (p ⁻¹' (D.support : Set Y)) := by
  rw [← Scheme.IdealSheafData.vanishingIdeal_support,
    Scheme.IdealSheafData.support_comap,vanishing]
  apply congrArg Scheme.IdealSheafData.vanishingIdeal
  apply SetLike.coe_injective
  exact (D.support.isClosed.preimage p.continuous).closure_eq.symm

namespace OverBase
variable {K E Ω I : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] [Algebra (TorusField E f.s l) Ω]
    [IsScalarTower (RingOf E f.s l) (TorusField E f.s l) Ω]
    [FiniteDimensional (TorusField E f.s l) Ω] {ρ : K →+* E} {η : Ω} {x : I → E}
    {V : Cover f P ρ η} {B : Base ρ x} (τ : OverBase V B)
local notation "T" => ChartTarget.space B.X f.s l
local notation "D₀" => ChartTarget.D B.X f.s l

set_option maxHeartbeats 1000000 in
theorem simultaneous_resolution (hreg : RegularFactorial) (hD : V.D.radical = V.D)
    {n : ℕ} {u : Fin n → E} (hu : let _ := ρ.toAlgebra
                                 IsTranscendenceBasis K u)
    (j : Fin n → I) (hj : ∀ i, u i = x (j i))
    {S : Type} [Finite S] (v : S → RPH.Place K) :
    let t := fun _ : Option S => T
    ∃ g : Option S → (V.X ⟶ T),
      (∀ i, g i ≫ prod.fst = τ.proj ∧
        (∀ a, g i ≫ ChartTarget.coord B.X f.s l (.inl a) = V.q (.inl (a,true))) ∧
        (∀ m, V.i ≫ g i ≫ ChartTarget.coord B.X f.s l (.inr m) =
          atValue (affineValue V (i.map v) m) ≫ ProjectiveLine.chart) ∧
        V.D = ((D₀).comap (g i)).radical) ∧
      let a := V.fieldPoint ≫ Pi.lift (f := t) g
      let r := fun i => a.toImage.fromNormalization ≫ a.imageι ≫ Pi.π t i
      ∃ b : V.X ⟶ a.toImage.normalization, IsProper b ∧ Birat b ∧
        V.fieldPoint ≫ b = a.toImage.toNormalization ∧
        ∀ i, b ≫ r i = g i ∧
          Resolution (r i ≫ prod.fst ≫ B.π) (r i ⁻¹' ((D₀).support : Set T)) b := by
  intro t
  obtain ⟨g,hg,b,hd,hp,hb,hr⟩ := τ.simultaneous_normalization hreg hD v
  let a := V.fieldPoint ≫ Pi.lift (f := t) g
  let r := fun i => a.toImage.fromNormalization ≫ a.imageι ≫ Pi.π t i
  have := image_integral a
  have := to_image a
  have he : a.toImage ≫ a.imageι ≫ Pi.π t none = V.fieldPoint ≫ g none := by
    rw [← Category.assoc,Scheme.Hom.toImage_imageι]
    unfold a
    rw [Category.assoc,Pi.lift_comp_π]
  obtain ⟨hf,ht,hw,_⟩ := hg none
  have hbir := τ.normalized_birational hu j hj a.toImage _ _ he hf ht hw b hb
  refine ⟨g,hg,b,hp,hbir,hb,fun i => ⟨hr i,?_⟩⟩
  have hπ : b ≫ r i ≫ prod.fst ≫ B.π = V.π := by
    rw [← Category.assoc,show b ≫ r i = g i from hr i,← Category.assoc,(hg i).1,τ.over]
  have hbd : V.D = vanishing (b ⁻¹' (r i ⁻¹' ((D₀).support : Set T))) := by
    rw [(hg i).2.2.2,← show b ≫ r i = g i from hr i,reduced_pull]
    rfl
  exact ⟨V.integral,by rw [hπ]; exact V.sm,by rw [hπ]; exact V.proj,
    hbir,by rw [← hbd]; exact V.snc⟩

end OverBase
end RPH.ModelHeight
