module

public import RPH.BaseModelCore

@[expose] public section


/-! Existence of the parameter model, with an explicit point model
for the constant field. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.Projection RPH.GenericLaurent RPH.Laurent RPH.Series
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] RPH.ProjectiveLine.proper RPH.ProjectiveLine.chart_open
attribute [local instance] Base.ring Base.alg Base.ft Base.dom Base.integral Base.op
local notation "j₀" => RPH.ProjectiveLine.chart

variable {K E I : Type} [Field K] [Field E]

/-- A point suffices when every parameter is constant. -/
def Base.point (ρ : K →+* E) (h : Function.Surjective ρ) (x : I → E) : Base ρ x := by
  let t := atValue (0 : K) ≫ j₀
  have hp : OAI.NumberTheory.Vojta.Projective (𝟙 (sp K)) := by
    refine ⟨Fin 2,inferInstance,t,?_⟩
    have := separated_proj (sp K) (Fin 2)
    have : IsClosedImmersion (prod.lift (𝟙 (sp K)) t ≫ prod.fst) := by
      rw [prod.lift_fst]
      infer_instance
    exact IsClosedImmersion.of_comp _ prod.fst
  let u (i : I) := (h (x i)).choose
  exact {
    R := K, X := sp K, π := 𝟙 _, proj := hp, i := 𝟙 _,
    hi := by rw [Category.id_comp,Algebra.algebraMap_self,spMap,CommRingCat.ofHom_id,Spec.map_id]
    ι := ρ, inj := ρ.injective
    field := fun y => ⟨(h y).choose,1,by simp,by simp [(h y).choose_spec]⟩
    hc := fun _ => rfl, u := u, hu := fun i => (h (x i)).choose_spec
    q := fun i => atValue (u i) ≫ j₀, hq := fun _ => Category.id_comp _
  }

variable [NumberField K]

/-- All the parameters (including a chosen transcendence basis) are
resolved simultaneously, before choosing any covering field. -/
theorem exists_base [Finite I] (setup : Setup) (ρ : K →+* E)
    (hρ : FiniteParameters ρ) (x : I → E) :
    ∃ B : Base ρ x, Function.Surjective ρ → IsIso B.π := by
  by_cases hs : Function.Surjective ρ
  · exact ⟨Base.point ρ hs x,fun _ => show IsIso (𝟙 (sp K)) by infer_instance⟩
  let _ := ρ.toAlgebra
  let _ := Fintype.ofFinite I
  have : Algebra.EssFiniteType K E := IntermediateField.fg_top_iff.mp hρ
  obtain ⟨A,hA,hF,hx⟩ := finite_model K (Finset.univ.image x)
  let u (j : I) : A := ⟨x j,hx _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  have him : Immersions K := fun R _ _ _ => RPH.ProjectiveLine.embedding K R
  obtain ⟨X,π,a,ha,i,q,_,hX,hsm,hpr,hp,hi,hπ,_,_,hq,_⟩ :=
    smooth_model (J := Fin 2) setup him u (fun _ : Empty => (0 : A)) j₀
  let R := Localization.Away a
  have : IsDomain R := Localization.Away.isDomain ha
  let g : A →ₐ[K] R := IsScalarTower.toAlgHom K A R
  obtain ⟨ι,hι,hι'⟩ := localize_embedding (algebraMap A E) (IsFractionRing.injective A E) a ha
  have h (z : A) : ι (g z) = z := hι' _
  refine ⟨{
    R := R, X := X, π := π, proj := hp, i := i, hi := hπ, ι := ι, inj := hι,
    field := ?_, hc := ?_, u := g ∘ u, hu := fun j => h (u j), q := q, hq := hq
  },fun h' => False.elim (hs h')⟩
  · intro y
    obtain ⟨r,s,hs',hy⟩ := IsFractionRing.div_surjective A y
    refine ⟨g r,g s,?_,?_⟩
    · rw [h s]
      exact (map_ne_zero_iff _ (IsFractionRing.injective A E)).mpr (nonZeroDivisors.ne_zero hs')
    · rw [h,h]
      exact hy
  · intro z
    rw [IsScalarTower.algebraMap_apply K A R,hι']
    rfl

end RPH.ModelHeight
