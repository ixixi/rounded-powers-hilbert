module

public import RPH.BaseModelGeneric

@[expose] public section


/-! The parameter basis and the untranslated coordinates give an
algebraic extension of the function field of the simultaneous graph. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Vojta
open RPH.ModelHeight.Fibre RPH.LogForm
open scoped Classical
namespace RPH.ModelHeight.Graph
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] ProjectiveLine.chart_open
variable {K Ω I : Type} [Field K] [Field Ω] {X Y : Scheme.{0}}

theorem eval_comp_range (p : sp Ω ⟶ X) (q : X ⟶ Y) :
    (evalAt (p ≫ q)).range ≤ (evalAt p).range := by
  rintro _ ⟨r,rfl⟩
  refine ⟨q.stalkMap (supp p) r,?_⟩
  exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.stalkClosedPointTo_comp p q)) r).symm

theorem eval_affine {R : Type} [CommRing R] (g : R →+* Ω) (r : R) :
    g r ∈ (evalAt (spMap g)).range := by
  let z := (Scheme.ΓSpecIso (.of R)).inv r
  refine ⟨(sp R).presheaf.germ ⊤ _ trivial z,?_⟩
  have he := Scheme.germ_stalkClosedPointTo_Spec (CommRingCat.ofHom g)
  have hf := congrArg ((Scheme.ΓSpecIso (.of R)).inv ≫ ·) he
  rw [Iso.inv_hom_id_assoc] at hf
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hf) r

theorem eval_line (p : sp Ω ⟶ X) (q : X ⟶ ProjectiveLine.line) {z : Ω}
    (he : p ≫ q = atValue z ≫ ProjectiveLine.chart) : z ∈ (evalAt p).range := by
  apply eval_comp_range p q
  rw [he]
  let a := atValue z
  let x := supp a
  let r := (Scheme.ΓSpecIso (.of (Polynomial ℤ))).inv Polynomial.X
  let t := (sp (Polynomial ℤ)).presheaf.germ ⊤ x trivial r
  have h : evalAt a t = z := by
    have he' := Scheme.germ_stalkClosedPointTo_Spec
      (CommRingCat.ofHom (Polynomial.eval₂RingHom (Int.castRingHom Ω) z))
    have hf := congrArg ((Scheme.ΓSpecIso (.of (Polynomial ℤ))).inv ≫ ·) he'
    rw [Iso.inv_hom_id_assoc] at hf
    exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hf) Polynomial.X).trans
      (by simp)
  refine ⟨inv (ProjectiveLine.chart.stalkMap x) t,?_⟩
  have he' : inv (ProjectiveLine.chart.stalkMap x) ≫
      Scheme.stalkClosedPointTo (a ≫ ProjectiveLine.chart) = Scheme.stalkClosedPointTo a := by
    erw [Scheme.stalkClosedPointTo_comp,IsIso.inv_hom_id_assoc]
  exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he') t).trans h

variable [Algebra K Ω]

theorem algebraic_of_basis {R : Type} [CommRing R] [Algebra R Ω]
    (hi : Function.Injective (algebraMap R Ω))
    (hc : ∀ c : K, algebraMap K Ω c ∈ (algebraMap R Ω).range)
    {v : I → Ω} (hv : IsTranscendenceBasis K v)
    (h : ∀ i, v i ∈ (algebraMap R Ω).range) : Algebra.IsAlgebraic R Ω := by
  let A := Algebra.adjoin K (Set.range v)
  have hm (z : Ω) (hz : z ∈ Algebra.adjoin K (Set.range v)) : z ∈ (algebraMap R Ω).range := by
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨i,rfl⟩ := hz
      exact h i
    | algebraMap z => exact hc z
    | add _ _ _ _ hx hy => exact (algebraMap R Ω).range.add_mem hx hy
    | mul _ _ _ _ hx hy => exact (algebraMap R Ω).range.mul_mem hx hy
  obtain ⟨g,hg⟩ := lift_ring (algebraMap R Ω) hi (algebraMap A Ω) (fun z => hm _ z.property)
  let _ := g.toAlgebra
  have : IsScalarTower A R Ω := .of_algebraMap_eq (fun r => (hg r).symm)
  have : Algebra.IsAlgebraic A Ω := hv.isAlgebraic
  apply Algebra.IsAlgebraic.extendScalars (R := A)
  intro x y hxy
  exact Subtype.ext ((hg x).symm.trans ((congrArg (algebraMap R Ω) hxy).trans (hg y)))

variable [AlgebraicGeometry.IsIntegral X]

theorem algebraic_affine (p : sp Ω ⟶ X) [IsDominant p]
    (hc : ∀ c : K, algebraMap K Ω c ∈ (evalAt p).range)
    {v : I → Ω} (hv : IsTranscendenceBasis K v) (h : ∀ i, v i ∈ (evalAt p).range)
    (U : X.Opens) (ha : IsAffineOpen U) (hu : supp p ∈ U) :
    let _ := (scalar (evalAt p) U hu).toAlgebra
    Algebra.IsAlgebraic Γ(X,U) Ω := by
  suffices aux : ∀ x : X, x = genericPoint X → ∀ (g : O x →+* Ω),
      (∀ c : K, algebraMap K Ω c ∈ g.range) → (∀ i, v i ∈ g.range) →
      ∀ (h' : x ∈ U),
        let _ := (scalar g U h').toAlgebra
        Algebra.IsAlgebraic Γ(X,U) Ω from
    aux _ (generic p) _ hc h hu
  rintro _ rfl g hc' h' hu' _
  have : Nonempty U := ⟨⟨_,hu'⟩⟩
  let _ := (show X.functionField →+* Ω from g).toAlgebra
  have := functionField_isFractionRing_of_isAffineOpen X U ha
  have : IsScalarTower Γ(X,U) X.functionField Ω := .of_algebraMap_eq' rfl
  have : Algebra.IsAlgebraic X.functionField Ω :=
    algebraic_of_basis (algebraMap X.functionField Ω).injective hc' hv h'
  exact ⟨fun z => (IsFractionRing.isAlgebraic_iff Γ(X,U) X.functionField Ω).mpr
    (Algebra.IsAlgebraic.isAlgebraic z)⟩

end RPH.ModelHeight.Graph
