module

public import RPH.BaseModelCharts
public import Mathlib.Data.Fintype.Option

@[expose] public section


/-! Separatedness for the finite products used in the simultaneous
graph. It ensures properness of the map from the projective source. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Vojta
open scoped Classical
namespace RPH.ModelHeight.ChartTarget
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {X Y : Scheme.{0}}

theorem separated_of (g : X ⟶ Y) [IsSeparated g] [Y.IsSeparated] : X.IsSeparated := by
  constructor
  rw [← terminal.comp_from g]
  infer_instance

theorem separated_pair (X Y : Scheme.{0}) [X.IsSeparated] [Y.IsSeparated] :
    (X ⨯ Y).IsSeparated := by
  have : IsSeparated (prod.fst : X ⨯ Y ⟶ X) := by
    rw [← prodIsoPullback_hom_fst]
    infer_instance
  exact separated_of prod.fst

theorem separated_power (X : Scheme.{0}) [X.IsSeparated] (J : Type) [Finite J] :
    (∏ᶜ (fun _ : J => X)).IsSeparated := by
  refine Finite.induction_empty_option
    (P := fun I => ∀ [Finite I], (∏ᶜ (fun _ : I => X)).IsSeparated) ?_ ?_ ?_ J
  · intro α β e h hβ
    have : Finite α := Finite.of_equiv β e.symm
    have : (∏ᶜ ((fun _ : β => X) ∘ e)).IsSeparated := h
    exact separated_of (Pi.reindex e (fun _ => X)).inv
  · intro _
    constructor
    have : Mono (terminal.from (∏ᶜ (fun _ : PEmpty => X))) := by
      constructor
      intro T p q _
      apply Pi.hom_ext
      intro i
      exact i.elim
    infer_instance
  · intro α _ h _
    have : (∏ᶜ (fun _ : α => X)).IsSeparated := h
    have := separated_pair (∏ᶜ (fun _ : α => X)) X
    let a := fun _ : α => X
    let b := fun _ : Option α => X
    let g := prod.lift (Pi.lift (f := a) (fun i => Pi.π b (.some i))) (Pi.π b none)
    have : Mono g := by
      constructor
      intro T p q hp
      apply Pi.hom_ext
      rintro (_|i)
      · simpa [g] using congrArg (· ≫ prod.snd) hp
      · simpa [g] using congrArg (· ≫ prod.fst ≫ Pi.π a i) hp
    exact separated_of g

theorem separated (X : Scheme.{0}) [X.IsSeparated] (s l : ℕ) : (space X s l).IsSeparated := by
  have : ProjectiveLine.line.IsSeparated := by
    have := ProjectiveLine.proper
    exact ⟨inferInstance⟩
  have : (∏ᶜ lines s l).IsSeparated := separated_power ProjectiveLine.line (Fin s ⊕ Fin l)
  exact separated_pair _ _

end RPH.ModelHeight.ChartTarget
