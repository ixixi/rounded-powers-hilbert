module

public import RPH.BaseModelAlgebraic
public import RPH.BaseModelBirational

@[expose] public section


/-! The smooth model is a proper birational model of the normalization
of the simultaneous graph in the covering field. The boundary is
the reduced inverse image of the boundary on any factor. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.Projection RPH.GenericLaurent RPH.Laurent RPH.Series RPH.LogForm
open RPH.ModelHeight.Fibre
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Base.ring Base.alg Base.ft Base.dom Base.integral Base.op Base.proper
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral Cover.op
attribute [local instance] Cover.proper Cover.sm
variable {K E Ω I : Type} [Field K] [NumberField K] [Field E] [Field Ω]

omit [NumberField K] in
theorem Graph.birational_of_coordinates [Algebra K Ω] {v : I → Ω}
    (hv : IsTranscendenceBasis K v) {X Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (p : sp Ω ⟶ X) [IsDominant p] (π : X ⟶ sp K) (hπ : p ≫ π = spMap (algebraMap K Ω))
    (he : ∀ i, ∃ w : X ⟶ ProjectiveLine.line, p ≫ w = atValue (v i) ≫ ProjectiveLine.chart)
    (b : Y ⟶ p.normalization) [IsProper b] (q : sp Ω ⟶ Y) [IsDominant q]
    (hq : q ≫ b = p.toNormalization) : Birat b := by
  have hc (c : K) : algebraMap K Ω c ∈ (evalAt p).range := by
    apply eval_comp_range p π
    rw [hπ]
    exact eval_affine _ c
  have h (i) : v i ∈ (evalAt p).range := by
    obtain ⟨w,hw⟩ := he i
    exact eval_line p w hw
  obtain ⟨U,ha,hu,_⟩ := exists_isAffineOpen_mem_and_subset (X := X)
    (x := supp p) (U := ⊤) trivial
  exact birational_over_normalization p U ha hu (algebraic_affine p hc hv h U ha hu) b q hq

namespace OverBase
variable {k p l c : ℕ} {a : ℕ → Fin k → ℝ} {f : LocalFrame a K} {P : Split (f.W c) p l}
    [Algebra (RingOf E f.s l) Ω] [Algebra (TorusField E f.s l) Ω]
    [IsScalarTower (RingOf E f.s l) (TorusField E f.s l) Ω]
    [FiniteDimensional (TorusField E f.s l) Ω] {ρ : K →+* E} {η : Ω} {x : I → E}
    {V : Cover f P ρ η} {B : Base ρ x} (τ : OverBase V B)
local notation "T" => ChartTarget.space B.X f.s l
local notation "π₀" => ChartTarget.coord B.X f.s l
local notation "κ₀" => RingHom.comp (algebraMap (RingOf E f.s l) Ω)
  (algebraMap E (RingOf E f.s l))

variable {n : ℕ} {u : Fin n → E}
    (hu : let _ := ρ.toAlgebra
          IsTranscendenceBasis K u) (j : Fin n → I) (hj : ∀ i, u i = x (j i))

include hu hj in
set_option maxHeartbeats 850000 in
theorem normalized_birational {Z : Scheme.{0}} [AlgebraicGeometry.IsIntegral Z]
    (p : sp Ω ⟶ Z) [IsDominant p] (z : Z ⟶ T) (g : V.X ⟶ T)
    (h : p ≫ z = V.fieldPoint ≫ g) (hb : g ≫ prod.fst = τ.proj)
    (ht : ∀ a, g ≫ π₀ (.inl a) = V.q (.inl (a,true)))
    (hw : ∀ m, V.i ≫ g ≫ π₀ (.inr m) =
      atValue (V.u (.inr m)) ≫ ProjectiveLine.chart)
    (b : V.X ⟶ p.normalization) [IsProper b]
    (hq : V.fieldPoint ≫ b = p.toNormalization) : Birat b := by
  let _ := ρ.toAlgebra
  let _ := (κ₀).toAlgebra
  let _ := ((κ₀).comp ρ).toAlgebra
  have : IsScalarTower K E Ω := .of_algebraMap_eq' rfl
  have : IsScalarTower E (RingOf E f.s l) Ω := .of_algebraMap_eq' rfl
  have hv := laurent_basis (L := Ω) (s := f.s) (l := l) (K := K) (u := u) hu
  have : IsDominant V.i := ⟨V.i.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have : IsDominant (spMap V.ι) := ModelHeight.dominant V.inj
  have hπ : p ≫ z ≫ prod.fst ≫ B.π = spMap (algebraMap K Ω) := by
    rw [← Category.assoc,h,Category.assoc,← Category.assoc g,hb,τ.over,Cover.fieldPoint,
      Category.assoc,V.hi,spMap,spMap,← Spec.map_comp,← CommRingCat.ofHom_comp,
      show V.ι.comp (algebraMap K V.R) = algebraMap K Ω from RingHom.ext V.hc]
  apply Graph.birational_of_coordinates hv p _ hπ _ b V.fieldPoint hq
  rintro (i|i|i)
  · refine ⟨z ≫ prod.fst ≫ B.q (j i),?_⟩
    change _ = atValue (κ₀ (u i)) ≫ ProjectiveLine.chart
    rw [← Category.assoc,h,Category.assoc,← Category.assoc g,hb,Cover.fieldPoint,
      Category.assoc,(τ.coordinate _).2,← Category.assoc,hj,← (τ.coordinate _).1]
    exact congrArg (· ≫ ProjectiveLine.chart) (atValue_map V.ι _)
  · refine ⟨z ≫ π₀ (.inl i),?_⟩
    rw [← Category.assoc,h,Category.assoc,ht,Cover.fieldPoint,Category.assoc,V.hq,
      ← Category.assoc]
    exact congrArg (· ≫ ProjectiveLine.chart)
      ((atValue_map V.ι _).trans (congrArg atValue (V.hu (.inl (i,true)))))
  · refine ⟨z ≫ π₀ (.inr i),?_⟩
    rw [← Category.assoc,h,Category.assoc,Cover.fieldPoint,Category.assoc,hw,
      ← Category.assoc]
    exact congrArg (· ≫ ProjectiveLine.chart)
      ((atValue_map V.ι _).trans (congrArg atValue (V.hu (.inr i))))

end OverBase
end RPH.ModelHeight
