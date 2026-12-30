module

public import RPH.LogUniversal
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section


/-! A family of alternating maps on stalks gives a sheaf alternating
map into pointwise functions. -/
noncomputable section
open CategoryTheory Opposite AlgebraicGeometry OAI.NumberTheory.Vojta
open RPH.ModelHeight RPH.ModelHeight.Glue Module
namespace RPH.LogForm
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {X : Scheme.{0}} {M C : X.Modules} {n : ℕ}
    (A : ∀ y : X, stalk M y [⋀^Fin n]→ₗ[O y] O y)

def germRows (U : X.Opens) (z : U) (s : Fin n → Γ(M,U)) : Fin n → stalk M z.val :=
  fun i => germ M (s i) z.val z.property

theorem germRows_update [DecidableEq (Fin n)] (U : X.Opens) (z : U) (s : Fin n → Γ(M,U)) (i : Fin n) (t : Γ(M,U)) :
    germRows U z (Function.update s i t) =
      Function.update (germRows U z s) i (germ M t z.val z.property) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [germRows]
  simp [germRows,h]

def rawAlt : Alt M (raw X) n where
  app U := {
    toFun := fun s (z : U) => A z.val (germRows U z s)
    map_update_add' := by
      intro _ s i t u
      funext z
      change A z.val (germRows U z (Function.update s i (t + u))) =
        A z.val (germRows U z (Function.update s i t)) +
          A z.val (germRows U z (Function.update s i u))
      rw [germRows_update,germRows_update,germRows_update]
      have h : germ M (t + u) _ z.property =
          germ M t _ z.property + germ M u _ z.property :=
        map_add (M.presheaf.germ U _ z.property).hom t u
      rw [h,(A z.val).map_update_add]
    map_update_smul' := by
      intro _ s i r t
      funext z
      change A z.val (germRows U z (Function.update s i (r • t))) =
        X.presheaf.germ U _ z.property r • A z.val (germRows U z (Function.update s i t))
      rw [germRows_update,germRows_update]
      have h : germ M (r • t) _ z.property =
          X.presheaf.germ U _ z.property r • germ M t _ z.property :=
        (presheaf M).germ_smul _ _ z.property r t
      rw [h,(A z.val).map_update_smul]
    map_eq_zero_of_eq' := by
      intro s i j he hne
      funext z
      exact (A z.val).map_eq_zero_of_eq (germRows U z s)
        (congrArg (M.presheaf.germ U _ z.property) he) hne }
  natural := by
    intro U V i s
    funext z
    apply congrArg (A z.val)
    funext j
    exact (M.presheaf.germ_res_apply i _ z.property (s j)).symm

theorem sheaf_determinant (h : IsExteriorPower M C n)
    (a : ∀ y : X, Basis (Fin n) (O y) (stalk M y)) :
    ∃ (w : Alt M C n) (t : ∀ y, stalk C y →ₗ[O y] O y),
      ∀ (U : X.Opens) (y : U) (s : Fin n → Γ(M,U)),
        t y.val (germ C (w.app U s) y.val y.property) = (a y.val).det (germRows U y s) := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨h,he,_⟩ := hw (raw X) (rawAlt (fun y => (a y).det))
  refine ⟨w,pointMap h,fun U y s => ?_⟩
  apply (pointValue_germ h _ _ y.property _).trans
  exact congrFun (congrArg (asRaw (U := U)) (he U s)) y

end RPH.LogForm
