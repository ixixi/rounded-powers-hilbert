module

public import RPH.BaseModelCore
public import RPH.ModelHeightRefine

@[expose] public section


/-! The common projection is dominant and proper. Parameters extend
by composition with this projection, also after chart restriction. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.Projection RPH.GenericLaurent RPH.Laurent RPH.Series
open scoped Classical
namespace RPH.ModelHeight.OverBase
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] RPH.ProjectiveLine.proper RPH.ProjectiveLine.chart_open
attribute [local instance] Base.ring Base.alg Base.ft Base.dom Base.integral Base.op Base.proper
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral Cover.op Cover.proper

local notation "P₁" => RPH.ProjectiveLine.line
local notation "j₀" => RPH.ProjectiveLine.chart

variable {K E Ω I : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω} {x : I → E}
    {V : Cover f P ρ η} {B : Base ρ x} (τ : OverBase V B)
local notation "κ₀" => RingHom.comp (algebraMap (RingOf E f.s l) Ω)
  (algebraMap E (RingOf E f.s l))

theorem injective : Function.Injective τ.map := by
  intro a b h
  apply B.inj
  apply (κ₀).injective
  rw [← τ.comm,← τ.comm,h]

theorem dominant : IsDominant τ.proj := by
  have : IsDominant B.i := ⟨B.i.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have : IsDominant (spMap τ.map.toRingHom) := ModelHeight.dominant τ.injective
  have : IsDominant (V.i ≫ τ.proj) := by rw [τ.restrict]; infer_instance
  exact IsDominant.of_comp V.i τ.proj

theorem proper : IsProper τ.proj := by
  have : IsProper (τ.proj ≫ B.π) := by rw [τ.over]; infer_instance
  exact IsProper.of_comp τ.proj B.π

theorem coordinate (j : I) :
    V.ι (τ.map (B.u j)) = κ₀ (x j) ∧
    V.i ≫ τ.proj ≫ B.q j = atValue (τ.map (B.u j)) ≫ j₀ := by
  refine ⟨by rw [τ.comm,B.hu],?_⟩
  rw [← Category.assoc,τ.restrict,Category.assoc,B.hq,← Category.assoc]
  exact congrArg (· ≫ j₀) (atValue_map τ.map.toRingHom _)

theorem coordinate_unique (j : I) (y : V.R) (q : V.X ⟶ P₁)
    (hy : V.ι y = κ₀ (x j)) (hq : V.i ≫ q = atValue y ≫ j₀) :
    y = τ.map (B.u j) ∧ q = τ.proj ≫ B.q j := by
  have he := V.inj (hy.trans (τ.coordinate j).1.symm)
  refine ⟨he,?_⟩
  have : IsDominant V.i := ⟨V.i.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  apply ext_of_isDominant V.i
  rw [hq,he,(τ.coordinate j).2]

include τ in
theorem extendsOn (W : Finset Ω) (h : ∀ w ∈ W, ∃ j, κ₀ (x j) = w) :
    V.extendsOn W := by
  intro w hw
  obtain ⟨j,rfl⟩ := h w hw
  exact ⟨τ.map (B.u j),τ.proj ≫ B.q j,τ.coordinate j⟩

/-- Restriction of the covering chart leaves the projection unchanged. -/
def localize (a : V.R) (ha : a ≠ 0) : OverBase (V.localize a ha) B := by
  let g := IsScalarTower.toAlgHom K V.R (Localization.Away a)
  refine ⟨τ.proj,τ.over,g.comp τ.map,?_,?_⟩
  · intro z
    exact ((localize_embedding V.ι V.inj a ha).choose_spec.2 (τ.map z)).trans (τ.comm z)
  · change (restrictChart a ≫ V.i) ≫ τ.proj = _
    rw [Category.assoc,τ.restrict,← Category.assoc,restrictChart,spMap,spMap,
      ← Spec.map_comp,← CommRingCat.ofHom_comp]
    rfl

end RPH.ModelHeight.OverBase
