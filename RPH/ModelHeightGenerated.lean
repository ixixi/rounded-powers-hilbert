module

public import RPH.ModelHeightProduct
public import RPH.ModelHeightNormalize
public import RPH.ModelHeightRefine

@[expose] public section


/-! The generated auxiliary lines and the big line on the resolved
model. All integral sections belong to one family of Segre coordinates. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.Projection RPH.Laurent RPH.Series
open scoped Classical
namespace RPH.ModelHeight.Cover
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper Family.ft
variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω}
local notation "κ₀" => RingHom.comp (algebraMap (RingOf E f.s l) Ω)
  (algebraMap E (RingOf E f.s l))

variable (V : Cover f P ρ η) (setup : Setup) (A : Pencil)

theorem extendsOn_localize (W : Finset Ω) (h : V.extendsOn W) (u : V.R) (hu : u ≠ 0) :
    (V.localize u hu).extendsOn W := by
  intro w hw
  obtain ⟨y,q,hy,hq⟩ := h w hw
  let g := algebraMap V.R (Localization.Away u)
  refine ⟨g y,q,((localize_embedding V.ι V.inj u hu).choose_spec.2 y).trans hy,?_⟩
  change (restrictChart u ≫ V.i) ≫ q = _
  rw [Category.assoc,hq,← Category.assoc]
  exact congrArg (· ≫ ProjectiveLine.chart) (atValue_map g y)

include setup A in
theorem family_model {T : Type} [Field T] (κ : T →+* Ω) (W : Finset Ω)
    (hW : V.extendsOn W) (hk : ∀ w ∈ W, ∃ z, κ z = w) :
    ∃ (M : Arithmetic V.π) (F : Family (V.i ≫ M.j) V.ι), realizes F κ W := by
  choose u q hu hq using fun w : ↥W => hW _ w.property
  obtain ⟨M,t,ht⟩ := arithmetic V.π setup A q
  refine ⟨M,finite_family A setup (V.i ≫ M.j) V.ι κ W hk ?_⟩
  intro w hw
  let z : ↥W := ⟨w,hw⟩
  exact ⟨u z,t z,hu z,by rw [Category.assoc,ht,hq]⟩

include setup A in
theorem base_model (W : Finset Ω) (hW : V.extendsOn W) (hk : ∀ w ∈ W, ∃ z, κ₀ z = w) :
    ∃ (H : V.X.Modules) (_ : IsLine H) (d : Metric V.π H),
      IntegralGenerators V.i V.hi V.ι d κ₀ ∧
      ∃ t : Γ(H,⊤), OAI.NumberTheory.Vojta.value d.b t V.fieldPoint trivial ≠ 0 ∧
        ∀ w ∈ W, ∃ s : Γ(H,⊤), OAI.NumberTheory.Vojta.value d.b s V.fieldPoint trivial /
          OAI.NumberTheory.Vojta.value d.b t V.fieldPoint trivial = w := by
  obtain ⟨M,F,hF,hg⟩ := V.family_model setup A κ₀ W hW hk
  obtain ⟨H,hH,d,hi,t,ht,hr⟩ := V.normalized_family M F setup κ₀ hF
  refine ⟨H,hH,d,hi,t,ht,?_⟩
  intro w hw
  obtain ⟨j,rfl⟩ := hg w hw
  exact hr j

include setup A in
theorem big_model (W : Finset Ω) (hW : V.extendsOn W)
    (hw : let _ := (RingHom.comp κ₀ ρ).toAlgebra
          Algebra.IsAlgebraic (IntermediateField.adjoin K (↑W : Set Ω)) Ω) :
    ∃ (H : V.X.Modules) (_ : IsLine H) (_ : Big V.π H) (d : Metric V.π H),
      IntegralGenerators V.i V.hi V.ι d (RingHom.id Ω) := by
  obtain ⟨M,F,_,hg⟩ := V.family_model setup A (RingHom.id Ω) W hW (fun _ _ => ⟨_,rfl⟩)
  exact V.big_family M F setup W hw hg

end RPH.ModelHeight.Cover
