module

public import RPH.BaseModelCover
public import RPH.BaseModelCharts
public import RPH.BaseModelScalar
public import RPH.LogSelection

@[expose] public section


/-! A fixed smooth parameter model for all the simultaneous charts.
The parameter field, its coordinates and a transcendence basis are
chosen before the covering field, the pole and the resolution. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.Projection RPH.GenericLaurent RPH.Laurent RPH.Series RPH.LogForm
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Base.ring Base.alg Base.ft Base.dom Base.integral Base.op
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral Cover.op

variable {K E Ω I : Type} [Field K] [NumberField K] [Field E] [Field Ω]

theorem exists_parameter_model (setup : Setup) (ρ : K →+* E) (hρ : FiniteParameters ρ) :
    let _ := ρ.toAlgebra
    ∃ (I : Type) (_ : Fintype I) (x : I → E) (n : ℕ) (u : Fin n → E) (j : Fin n → I)
      (B : Base ρ x), IntermediateField.adjoin K (Set.range x) = ⊤ ∧
      IsTranscendenceBasis K u ∧ (∀ i, u i = x (j i)) ∧
      (Function.Surjective ρ → IsIso B.π) ∧ ∃ e : B.X.functionField ≃+* E, B.Compatible e := by
  intro _
  obtain ⟨W,hW⟩ := show (⊤ : IntermediateField K E).FG from hρ
  let x := ((↑) : (↑W : Set E) → E)
  have hx : IntermediateField.adjoin K (Set.range x) = ⊤ := by
    rw [show Set.range x = (↑W : Set E) from Subtype.range_coe]
    exact hW
  obtain ⟨n,u,hu,hm⟩ := regular_selection x hx (S := Set.range x)
    (fun i => Or.inl (Set.mem_range_self _))
  choose j hj using hm
  obtain ⟨B,hB⟩ := exists_base setup ρ hρ x
  exact ⟨_,inferInstance,x,n,u,j,B,hx,hu,fun i => (hj i).symm,hB,B.field_identification⟩

namespace OverBase
variable {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {x : I → E}
    {V : Cover f P ρ η} {B : Base ρ x} (τ : OverBase V B)
local notation "κ₀" => RingHom.comp (algebraMap (RingOf E f.s l) Ω)
  (algebraMap E (RingOf E f.s l))

include τ in
theorem extends_baseValues [Algebra E Ω] [IsScalarTower E (RingOf E f.s l) Ω]
    {J : Type} [Fintype J] (y : J → E) (h : ∀ j, y j ∈ Set.range x) :
    V.extendsOn (baseValues y Ω) := by
  apply τ.extendsOn
  intro w hw
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨j,hj⟩ := h i
  refine ⟨j,?_⟩
  rw [hj]
  exact (IsScalarTower.algebraMap_apply E (RingOf E f.s l) Ω (y i)).symm

theorem preimage_generic (U : B.X.Opens) [Nonempty U] : supp V.fieldPoint ∈ τ.proj ⁻¹ᵁ U := by
  change supp (V.fieldPoint ≫ τ.proj) ∈ U
  rw [τ.fieldPoint_proj]
  change B.fieldPoint (spMap κ₀ (IsLocalRing.closedPoint Ω)) ∈ U
  rw [Subsingleton.elim (spMap κ₀ (IsLocalRing.closedPoint Ω)) (IsLocalRing.closedPoint E)]
  exact B.field_mem U

theorem preimage_nonempty (U : B.X.Opens) [Nonempty U] : Nonempty (τ.proj ⁻¹ᵁ U) :=
  ⟨⟨_,τ.preimage_generic U⟩⟩

theorem functionField_pull {σ : V.X.functionField ≃+* Ω} (hσ : Compatible V σ)
    {e : B.X.functionField ≃+* E} (he : B.Compatible e)
    (U : B.X.Opens) [Nonempty U] (r : Γ(B.X,U)) :
    let _ := τ.preimage_nonempty U
    σ (V.X.germToFunctionField _ (τ.proj.app U r)) = κ₀ (e (B.X.germToFunctionField U r)) := by
  intro _
  rw [hσ _ (τ.preimage_generic U),he U (B.field_mem U)]
  exact τ.scalar_proj U r (τ.preimage_generic U)

local notation "T" => ChartTarget.space B.X f.s l
local notation "π₀" => ChartTarget.coord B.X f.s l
local notation "D₀" => ChartTarget.D B.X f.s l

theorem reduced_charts (hD : V.D.radical = V.D) :
    ∃ g : Option (RPH.Place K) → (V.X ⟶ T), ∀ v,
      g v ≫ prod.fst = τ.proj ∧
      g v ≫ prod.fst ≫ B.π = V.π ∧
      (∀ a, g v ≫ π₀ (.inl a) = V.q (.inl (a,true))) ∧
      (∀ j, V.i ≫ g v ≫ π₀ (.inr j) =
        atValue (affineValue V v j) ≫ RPH.ProjectiveLine.chart) ∧
      (V.D.support : Set V.X) = g v ⁻¹' ((D₀).support : Set T) ∧
      V.D = ((D₀).comap (g v)).radical := by
  obtain ⟨g,hg⟩ := τ.charts
  refine ⟨g,fun v => ?_⟩
  obtain ⟨hb,hπ,ht,hw,hd,hr⟩ := hg v
  exact ⟨hb,hπ,ht,hw,hd,hD.symm.trans hr⟩

end OverBase
end RPH.ModelHeight
