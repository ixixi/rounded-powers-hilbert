module

public import RPH.LogStalk
public import RPH.LogField

@[expose] public section


/-! On an affine open of the actual integral cover, the same function
field comparison gives the fractions in every stalk. -/
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open RPH.Projection RPH.ModelHeight RPH.Laurent RPH.ModelHeight.Fibre RPH.DivisorOrder
namespace RPH.LogForm
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral
attribute [local instance] Cover.op Cover.sm Cover.proper
variable {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] {Ω : Type} [Field Ω]
    (σ : X.functionField ≃+* Ω)

def inField (U : X.Opens) [Nonempty U] : Γ(X,U) →+* Ω :=
  σ.toRingHom.comp (X.germToFunctionField U).hom

def fromStalk (y : X) : O y →+* Ω :=
  σ.toRingHom.comp (algebraMap (O y) X.functionField)

theorem fromStalk_germ {U : X.Opens} [Nonempty U] {y : X} (h : y ∈ U) (r : Γ(X,U)) :
    fromStalk σ y (X.presheaf.germ U y h r) = inField σ U r := by
  rw [fromStalk,RingHom.comp_apply,Scheme.algebraMap_germ_eq_germToFunctionField]
  rfl

theorem fraction_affine {U : X.Opens} [Nonempty U] (ha : IsAffineOpen U) :
    let _ := (inField σ U).toAlgebra
    IsFractionRing Γ(X,U) Ω := by
  let _ := (inField σ U).toAlgebra
  have := functionField_isFractionRing_of_isAffineOpen X U ha
  exact IsFractionRing.of_algEquiv (show X.functionField ≃ₐ[Γ(X,U)] Ω from
    { σ with commutes' := fun _ => rfl })

theorem fraction_stalk (y : X) :
    let _ := (fromStalk σ y).toAlgebra
    IsFractionRing (O y) Ω := by
  let _ := (fromStalk σ y).toAlgebra
  exact IsFractionRing.of_algEquiv (show X.functionField ≃ₐ[O y] Ω from
    { σ with commutes' := fun _ => rfl })

theorem stalk_fraction {U : X.Opens} [Nonempty U] (ha : IsAffineOpen U) (y : U)
    (z : O y.val) :
    let _ := (inField σ U).toAlgebra
    LocalFraction (ha.primeIdealOf y).asIdeal (fromStalk σ y.val z) := by
  let _ := (inField σ U).toAlgebra
  let _ := X.presheaf.algebra_section_stalk y
  have := ha.isLocalization_stalk y
  obtain ⟨⟨u,v⟩,he⟩ := IsLocalization.surj (ha.primeIdealOf y).asIdeal.primeCompl z
  refine ⟨v,v.property,u,?_⟩
  change z * X.presheaf.germ U y.val y.property v.val = X.presheaf.germ U y.val y.property u at he
  change inField σ U v.val * fromStalk σ y.val z = inField σ U u
  rw [mul_comm,← fromStalk_germ σ y.property,← map_mul,he,fromStalk_germ]

omit [AlgebraicGeometry.IsIntegral X] in
theorem stalk_prime {U : X.Opens} (ha : IsAffineOpen U) (y : U) (a : Γ(X,U))
    (h : X.presheaf.germ U y.val y.property a ∈ IsLocalRing.maximalIdeal (O y.val)) :
    a ∈ (ha.primeIdealOf y).asIdeal := by
  rw [ha.primeIdealOf_eq_map_closedPoint]
  exact h

end RPH.LogForm
