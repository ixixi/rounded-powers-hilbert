module

public import RPH.LogJacobian

@[expose] public section


/-! A change of differential basis downstairs acts on the rows of the
Jacobian by a matrix of unit determinant, including after pullback. -/
noncomputable section
open Module KaehlerDifferential
namespace RPH.LogForm
variable {K A C ι : Type} [Field K] [CommRing A] [CommRing C]
    [Algebra K A] [Algebra K C] [Algebra A C] [IsScalarTower K A C]
    [Fintype ι] [DecidableEq ι]

theorem change_of_parameters (x z : ι → A)
    (bx bz : Basis ι A (KaehlerDifferential K A))
    (hx : ∀ i, bx i = D K A (x i)) (hz : ∀ i, bz i = D K A (z i))
    (b : Basis ι C (KaehlerDifferential K C)) :
    ∃ M : Matrix ι ι C, IsUnit M.det ∧
      jacobian b (algebraMap A C ∘ z) = M * jacobian b (algebraMap A C ∘ x) := by
  let f := algebraMap A C
  let T := KaehlerDifferential.map K K A C
  have h (i : ι) : D K C (f (z i)) =
      ∑ j, f (bx.repr (bz i) j) • D K C (f (x j)) := by
    have h' := congrArg T (bx.sum_repr (bz i))
    simp only [T,map_sum,map_smul] at h'
    rw [← map_D K K A C,← hz,← h']
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hx,map_D]
    exact (IsScalarTower.algebraMap_smul C _ _).symm
  refine ⟨f.mapMatrix (bx.toMatrix bz).transpose,?_,?_⟩
  · rw [← RingHom.map_det,Matrix.det_transpose,← Basis.det_apply]
    exact (bx.isUnit_det bz).map f
  ext i j
  rw [Matrix.mul_apply]
  change b.coord j (D K C (f (z i))) = _
  rw [h,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul]
  rfl

end RPH.LogForm
