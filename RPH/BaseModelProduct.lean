module

public import RPH.BaseModelMap

@[expose] public section


/-! The compactified targets and their common boundary. Products in
schemes use the projective lines over the integers. The projection to
the first factor supplies the structure map to the number field. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open RPH.Projection RPH.GenericLaurent RPH.Laurent RPH.Series RPH.ProjectiveLine
open scoped Classical
namespace RPH.ModelHeight
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Base.ring Base.alg Base.ft Base.dom Base.integral Base.op
attribute [local instance] Cover.ring Cover.alg Cover.ft Cover.dom Cover.integral Cover.op

namespace ChartTarget
variable {X Y : Scheme.{0}} {s l : ℕ}

abbrev lines (s l : ℕ) : Fin s ⊕ Fin l → Scheme.{0} := fun _ => line
abbrev space (X : Scheme.{0}) (s l : ℕ) : Scheme.{0} := X ⨯ ∏ᶜ lines s l
abbrev coord (X : Scheme.{0}) (s l : ℕ) (j : Fin s ⊕ Fin l) : space X s l ⟶ line :=
  prod.snd ≫ Pi.π (lines s l) j

def lift (b : Y ⟶ X) (t : Fin s → (Y ⟶ line)) (w : Fin l → (Y ⟶ line)) :
    Y ⟶ space X s l :=
  prod.lift b (Pi.lift (f := lines s l) (Sum.elim t w))

theorem lift_base (b : Y ⟶ X) (t : Fin s → (Y ⟶ line)) (w : Fin l → (Y ⟶ line)) :
    lift b t w ≫ prod.fst = b := prod.lift_fst _ _

theorem lift_coord (b : Y ⟶ X) (t : Fin s → (Y ⟶ line)) (w : Fin l → (Y ⟶ line))
    (j : Fin s ⊕ Fin l) : lift b t w ≫ coord X s l j = Sum.elim t w j := by
  rw [lift,coord,← Category.assoc,prod.lift_snd,Pi.lift_comp_π]

/-- Zero and infinity for each torus coordinate, and only infinity for
the affine coordinates. No condition is imposed on the base point. -/
def boundary (X : Scheme.{0}) (s l : ℕ) : Set (space X s l) :=
  {y | (∃ a, coord X s l (.inl a) y ∉ Proj.basicOpen (grade 1) (RPH.ProjectiveLine.pivot 1 * other)) ∨
    ∃ j, coord X s l (.inr j) y ∉ Proj.basicOpen (grade 1) (RPH.ProjectiveLine.pivot 1)}

theorem closed_boundary (X : Scheme.{0}) (s l : ℕ) : IsClosed (boundary X s l) := by
  rw [boundary, Set.ofPred_or]
  apply IsClosed.union
  · rw [Set.ofPred_exists]
    exact isClosed_iUnion_of_finite (fun a =>
      ((Proj.basicOpen (grade 1) (RPH.ProjectiveLine.pivot 1 * other)).isOpen.preimage
        (coord X s l (.inl a)).continuous).isClosed_compl)
  · rw [Set.ofPred_exists]
    exact isClosed_iUnion_of_finite (fun j =>
      ((Proj.basicOpen (grade 1) (RPH.ProjectiveLine.pivot 1)).isOpen.preimage
        (coord X s l (.inr j)).continuous).isClosed_compl)

def D (X : Scheme.{0}) (s l : ℕ) : (space X s l).IdealSheafData :=
  vanishing (boundary X s l)

theorem support (X : Scheme.{0}) (s l : ℕ) :
    ((D X s l).support : Set (space X s l)) = boundary X s l := by
  change closure (boundary X s l) = _
  exact (closed_boundary X s l).closure_eq

theorem preimage (b : Y ⟶ X) (t : Fin s → (Y ⟶ line)) (w : Fin l → (Y ⟶ line)) :
    lift b t w ⁻¹' ((D X s l).support : Set (space X s l)) =
      {y | (∃ a, t a y ∉ Proj.basicOpen (grade 1) (RPH.ProjectiveLine.pivot 1 * other)) ∨
        ∃ j, w j y ∉ Proj.basicOpen (grade 1) (RPH.ProjectiveLine.pivot 1)} := by
  rw [support]
  ext y
  change ((∃ a, (lift b t w ≫ coord X s l (.inl a)) y ∉
    Proj.basicOpen (grade 1) (RPH.ProjectiveLine.pivot 1 * other)) ∨
    ∃ j, (lift b t w ≫ coord X s l (.inr j)) y ∉ Proj.basicOpen (grade 1) (RPH.ProjectiveLine.pivot 1)) ↔ _
  simp only [lift_coord,Sum.elim_inl,Sum.elim_inr,Set.mem_ofPred_eq]

end ChartTarget
end RPH.ModelHeight
