module

public import RPH.ModelHeightCover

@[expose] public section


/-! Shrink the affine chart without changing the smooth model, the
boundary, the projection maps, or the covering field. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.Projection RPH.GenericLaurent RPH.Laurent RPH.Series
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
attribute [local instance] RPH.ProjectiveLine.proper RPH.ProjectiveLine.chart_open

variable {K E Ω : Type} [Field K] [NumberField K] [Field E] [Field Ω]
    {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] {ρ : K →+* E} {η : Ω}

namespace Cover
variable (V : Cover f P ρ η)

def localize (a : V.R) (ha : a ≠ 0) : Cover f P ρ η := by
  let R := Localization.Away a
  have : IsDomain R := Localization.Away.isDomain ha
  let g : V.R →ₐ[K] R := IsScalarTower.toAlgHom K V.R R
  let ι := (localize_embedding V.ι V.inj a ha).choose
  have hι : Function.Injective ι := (localize_embedding V.ι V.inj a ha).choose_spec.1
  have hι' (b : V.R) : ι (algebraMap V.R R b) = V.ι b :=
    (localize_embedding V.ι V.inj a ha).choose_spec.2 b
  have h (b : V.R) : ι (g b) = V.ι b := hι' _
  have eq (q : V.X ⟶ RPH.ProjectiveLine.line) (u : V.R)
      (he : V.i ≫ q = atValue u ≫ RPH.ProjectiveLine.chart) :
      (restrictChart a ≫ V.i) ≫ q = atValue (g u) ≫ RPH.ProjectiveLine.chart := by
    rw [Category.assoc,he,← Category.assoc]
    exact congrArg (· ≫ RPH.ProjectiveLine.chart) (atValue_map _ _)
  refine {
    R := R, X := V.X, π := V.π, proj := V.proj, i := restrictChart a ≫ V.i,
    hi := ?_, ι := ι, inj := hι, field := ?_, hc := ?_, u := g ∘ V.u, tor := g ∘ V.tor,
    hu := fun j => (h _).trans (V.hu j), ht := fun w hw => (h _).trans (V.ht w hw),
    ξ := g V.ξ, pole := (h _).trans V.pole, q := V.q, hq := fun b => eq _ _ (V.hq b),
    extra := ?_, D := V.D, snc := V.snc, boundary := V.boundary }
  · rw [Category.assoc,V.hi,restrictChart,spMap,spMap,← Spec.map_comp,
      ← CommRingCat.ofHom_comp,← IsScalarTower.algebraMap_eq K V.R R]
  · intro y
    obtain ⟨b,d,hd,hy⟩ := V.field y
    exact ⟨g b,g d,by rw [h]; exact hd,by rw [h,h]; exact hy⟩
  · intro z
    rw [IsScalarTower.algebraMap_apply K V.R R,hι',V.hc]
  · intro v j
    obtain ⟨q,hq⟩ := V.extra v j
    rw [translate_map]
    exact ⟨q,eq _ _ hq⟩

theorem shrink_model (a : V.R) (ha : a ≠ 0) :
    ∃ W : Cover f P ρ η,
      V.X = W.X ∧ ∃ g : V.R →ₐ[K] W.R, IsUnit (g a) ∧ ∀ b, W.ι (g b) = V.ι b :=
  ⟨V.localize a ha,rfl,IsScalarTower.toAlgHom K V.R (Localization.Away a),
    IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a,
    (localize_embedding V.ι V.inj a ha).choose_spec.2⟩

end Cover
end RPH.ModelHeight
