module

public import RPH.BaseModelSimultaneous

@[expose] public section


/-! The parameter model resolves the closure of the chosen generators
in the product of projective lines over the number field. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Vojta
open RPH.ModelHeight.Fibre
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Base.ring Base.alg Base.ft Base.dom Base.integral Base.op Base.proper
variable {K E I : Type} [Field K] [Field E] {ρ : K →+* E} {x : I → E}

theorem Graph.eval_generated [Algebra K E] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (p : sp E ⟶ X) [IsDominant p] (π : X ⟶ sp K) (hπ : p ≫ π = spMap (algebraMap K E))
    (hx : IntermediateField.adjoin K (Set.range x) = ⊤)
    (he : ∀ i, ∃ w : X ⟶ ProjectiveLine.line, p ≫ w = atValue (x i) ≫ ProjectiveLine.chart) :
    Function.Bijective (evalAt p) := by
  have hc (c : K) : algebraMap K E c ∈ (evalAt p).range := by
    apply eval_comp_range p π
    rw [hπ]
    exact eval_affine _ c
  let L : IntermediateField K E :=
    { (evalAt p).range with
      algebraMap_mem' := hc
      inv_mem' := fun z hz => by
        rw [← one_div]
        exact quotient_mem p 1 z (evalAt p).range.one_mem hz }
  have hL : ⊤ ≤ L := by
    rw [← hx]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨w,hw⟩ := he i
    exact eval_line p w hw
  exact ⟨eval_injective p,fun z => hL (show z ∈ (⊤ : IntermediateField K E) from trivial)⟩

namespace Base
variable [Finite I] (B : Base ρ x)

abbrev coordinateMap : B.X ⟶ sp K ⨯ ∏ᶜ (fun _ : I => ProjectiveLine.line) :=
  prod.lift B.π (Pi.lift (f := fun _ : I => ProjectiveLine.line) B.q)

theorem coordinate_resolution
    (hx : let _ := ρ.toAlgebra
          IntermediateField.adjoin K (Set.range x) = ⊤) :
    let j := B.fieldPoint ≫ B.coordinateMap
    ∃ b : B.X ⟶ j.image, b ≫ j.imageι = B.coordinateMap ∧
      B.fieldPoint ≫ b = j.toImage ∧ IsProper b ∧ Birat b := by
  intro j
  let _ := ρ.toAlgebra
  let t := fun _ : I => ProjectiveLine.line
  have : IsDominant B.i := ⟨B.i.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have : IsDominant (spMap B.ι) := dominant B.inj
  have := IsSchemeTheoreticallyDominant.of_isDominant B.fieldPoint
  have h : j.imageι.ker ≤ B.coordinateMap.ker := by
    rw [Scheme.Hom.imageι,Scheme.IdealSheafData.ker_subschemeι]
    unfold j
    rw [Scheme.Hom.ker_comp,B.fieldPoint.ker_eq_bot,Scheme.IdealSheafData.map_bot]
  let b := IsClosedImmersion.lift j.imageι B.coordinateMap h
  have hb : b ≫ j.imageι = B.coordinateMap := IsClosedImmersion.lift_fac _ _ _
  have he : B.fieldPoint ≫ b = j.toImage := by
    rw [← cancel_mono j.imageι,Category.assoc,hb,Scheme.Hom.toImage_imageι]
  have : ProjectiveLine.line.IsSeparated := by
    have := ProjectiveLine.proper
    exact ⟨inferInstance⟩
  have : (∏ᶜ t).IsSeparated := ChartTarget.separated_power ProjectiveLine.line I
  have : (sp K ⨯ ∏ᶜ t).IsSeparated := ChartTarget.separated_pair _ _
  have hf : b ≫ j.imageι ≫ prod.fst = B.π := by
    rw [← Category.assoc,hb,coordinateMap,prod.lift_fst]
  have : IsProper (b ≫ j.imageι ≫ prod.fst) := by rw [hf]; infer_instance
  have hp : IsProper b := IsProper.of_comp b (j.imageι ≫ prod.fst)
  have := image_integral j
  have := to_image j
  have hπ : j.toImage ≫ j.imageι ≫ prod.fst = spMap (algebraMap K E) := by
    rw [← he,Category.assoc,hf,B.fieldPoint_over]
  refine ⟨b,hb,he,hp,Graph.birational b B.fieldPoint j.toImage he
    (Graph.eval_generated j.toImage _ hπ hx ?_)⟩
  intro i
  refine ⟨j.imageι ≫ prod.snd ≫ Pi.π t i,?_⟩
  rw [← Category.assoc,Scheme.Hom.toImage_imageι]
  unfold j
  rw [Category.assoc,coordinateMap,← Category.assoc (prod.lift _ _),prod.lift_snd,
    Pi.lift_comp_π,fieldPoint,Category.assoc,B.hq,← Category.assoc,← B.hu]
  exact congrArg (· ≫ ProjectiveLine.chart) (atValue_map B.ι _)

end Base
end RPH.ModelHeight
