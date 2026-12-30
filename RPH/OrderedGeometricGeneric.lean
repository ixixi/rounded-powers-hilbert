module

public import RPH.OrderedGeometricSquare
public import RPH.OrderedComplex

@[expose] public section


/-! Localizing the source over the generic point of the initial
coefficients, with its fraction field and its universal property. -/
noncomputable section
open scoped nonZeroDivisors TensorProduct
open MvPolynomial
namespace RPH.Ordered.Geometric
variable {V A L T : Type} [CommRing V] [IsDomain V] [CommRing A] [IsDomain A]
    [Field L] [Algebra A L] [IsFractionRing A L] [Field T] [Algebra T L]

theorem generic_square (i : V →+* A) (hi : Function.Injective i)
    (j : V →+* T) (hj : letI := j.toAlgebra; IsFractionRing V T)
    (h : (algebraMap A L).comp i = (algebraMap T L).comp j) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra R L)
      (_ : IsFractionRing R L) (_ : Algebra T R) (_ : IsScalarTower T R L)
      (u : A →+* R), (algebraMap R L).comp u = algebraMap A L ∧
      Square i j u (algebraMap T R) := by
  let _ := j.toAlgebra
  have : IsFractionRing V T := hj
  let M := V⁰.map i.toMonoidHom
  have hm : M ≤ A⁰ := by
    rintro _ ⟨v,hv,rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff i hi).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp hv))
  let R := Localization.subalgebra L M hm
  let u := algebraMap A R
  have hu (x : V⁰) : IsUnit ((u.comp i) x.val) :=
    IsLocalization.map_units R (⟨_,Submonoid.mem_map.mpr ⟨x.val,x.property,rfl⟩⟩ : M)
  let v : T →+* R := IsLocalization.lift hu
  have hv : v.comp j = u.comp i := IsLocalization.lift_comp hu
  let _ := v.toAlgebra
  have ht : IsScalarTower T R L := by
    apply IsScalarTower.of_algebraMap_eq'
    apply IsLocalization.ringHom_ext V⁰
    change (algebraMap T L).comp j = ((algebraMap R L).comp v).comp j
    rw [RingHom.comp_assoc,hv]
    exact h.symm
  refine ⟨R,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,ht,u,
    rfl,hv.symm,?_,fun a _ => IsLocalization.ringHom_ext M a⟩
  intro Z _ f g e
  have hf : ∀ x : M, IsUnit (f x.val) := by
    rintro ⟨_,x,hx,rfl⟩
    change IsUnit ((f.comp i) x)
    rw [e]
    exact (IsLocalization.map_units T (⟨x,hx⟩ : V⁰)).map g
  let l : R →+* Z := IsLocalization.lift hf
  have hl : l.comp u = f := IsLocalization.lift_comp hf
  refine ⟨l,hl,IsLocalization.ringHom_ext V⁰ ?_⟩
  change (l.comp v).comp j = g.comp j
  rw [RingHom.comp_assoc,hv,← RingHom.comp_assoc,hl,e]

theorem initial {d : ℕ} [Algebra ℂ L] (x : Fin d → L) (hi : AlgebraicIndependent ℂ x) :
    let T := IntermediateField.adjoin ℂ (Set.range x)
    ∃ j : Params d ℂ →+* T, (letI := j.toAlgebra; IsFractionRing (Params d ℂ) T) ∧
      (algebraMap T L).comp j = (aeval x).toRingHom := by
  intro T
  let z : Fin d → T := fun i => ⟨x i,IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩⟩
  let j := (aeval (R := ℂ) z).toRingHom
  have he : (algebraMap T L).comp j = (aeval x).toRingHom :=
    congrArg AlgHom.toRingHom (FreeClosure.mapped_eval T.val z)
  have hj : Function.Injective j := by
    apply Function.Injective.of_comp (f := algebraMap T L)
    exact show Function.Injective ((algebraMap T L).comp j) by rw [he]; exact hi
  refine ⟨j,?_,he⟩
  let _ := j.toAlgebra
  have : FaithfulSMul (Params d ℂ) T := (faithfulSMul_iff_algebraMap_injective _ _).mpr hj
  apply IsFractionRing.of_field
  intro a
  obtain ⟨p,q,h⟩ := (IntermediateField.mem_adjoin_range_iff ℂ x a).mp a.property
  refine ⟨p,q,(algebraMap T L).injective ?_⟩
  change a.val = algebraMap T L (j p / j q)
  rw [map_div₀,← RingHom.comp_apply,← RingHom.comp_apply,he]
  exact h

end RPH.Ordered.Geometric
