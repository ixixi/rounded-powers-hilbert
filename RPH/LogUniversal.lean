module

public import RPH.LogRaw

@[expose] public section


/-! The relative universal derivation represents all scalar derivations
on each stalk. The product of stalks is used only as a test sheaf. -/
noncomputable section
open CategoryTheory Opposite AlgebraicGeometry OAI.NumberTheory.Vojta
open RPH.ModelHeight RPH.ModelHeight.Glue
open scoped Classical
namespace RPH.LogForm
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ sp K} {M : X.Modules}
    (d : Relative π M) (hd : ∀ N : X.Modules, Function.Bijective (fun h : M ⟶ N =>
      d.postcomp h.val)) (y : X)

include hd

theorem stalk_factor (δ : AtDer π y) :
    ∃ φ : stalk M y →ₗ[O y] O y, ∀ r, φ (stalkD d y r) = δ r := by
  let η : ∀ z, AtDer π z := fun z => if e : y = z then e ▸ δ else by
    let _ := (baseGerm π z).toAlgebra
    exact 0
  have he : η y = δ := dite_eq_left rfl
  obtain ⟨h,hh⟩ := (hd (raw X)).surjective (rawDer η)
  refine ⟨pointMap h y,fun r => ?_⟩
  obtain ⟨U,hu,s,rfl⟩ := X.presheaf.exists_germ_eq r
  rw [stalkD_germ,← he]
  apply (pointValue_germ h y U hu (d.d s)).trans
  have e := PresheafOfModulesOfCommRing.Derivation.congr_d hh (X := op U) s
  exact congrFun (congrArg (asRaw (U := U)) e) ⟨y,hu⟩

theorem stalk_unique (φ ψ : stalk M y →ₗ[O y] O y)
    (he : ∀ r, φ (stalkD d y r) = ψ (stalkD d y r)) : φ = ψ := by
  let p : ∀ z, stalk M z →ₗ[O z] O z := fun z => if e : y = z then e ▸ φ else 0
  let q : ∀ z, stalk M z →ₗ[O z] O z := fun z => if e : y = z then e ▸ ψ else 0
  have hp : p y = φ := dite_eq_left rfl
  have hq : q y = ψ := dite_eq_left rfl
  have e : toRaw p = toRaw q := by
    apply (hd (raw X)).injective
    apply PresheafOfModulesOfCommRing.Derivation.ext
    funext U
    apply AddMonoidHom.ext
    intro r
    funext z
    change p z.val (germ M (d.d r) _ z.property) = q z.val (germ M (d.d r) _ z.property)
    obtain ⟨z,hz⟩ := z
    by_cases hy : y = z
    · subst z
      change p y (germ M (d.d r) _ hz) = q y (germ M (d.d r) _ hz)
      erw [hp,hq,← stalkD_germ d y U.unop hz r]
      exact he _
    change p z _ = q z _
    rw [show p z = 0 from dite_eq_right hy,show q z = 0 from dite_eq_right hy]
  apply LinearMap.ext
  intro s
  obtain ⟨U,hu,t,rfl⟩ := M.presheaf.exists_germ_eq s
  rw [← hp,← hq]
  exact congrArg (fun h : M ⟶ raw X => asRaw (h.app U t) ⟨_,hu⟩) e

end RPH.LogForm
