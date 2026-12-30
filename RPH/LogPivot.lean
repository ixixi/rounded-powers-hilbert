module

public import RPH.LogLocal

@[expose] public section


/-! Change of parameter chart. The correction in the top differential
is the product of the signed squares in the reciprocal charts. -/
noncomputable section
open Module KaehlerDifferential
namespace RPH.LogForm
variable {K E L ι : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
    [Fintype ι] (u : ι → E)

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem inverse_basis (h : IsTranscendenceBasis K u) {v : ι → E}
    (hv : ∀ i, v i = u i ∨ v i = (u i)⁻¹) : IsTranscendenceBasis K v := by
  have he : IntermediateField.adjoin K (Set.range u) = IntermediateField.adjoin K (Set.range v) := by
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨i,rfl⟩
      have hi := IntermediateField.subset_adjoin K (Set.range v) (Set.mem_range_self i)
      rcases hv i with he|he
      · rwa [← he]
      · rw [he] at hi
        simpa using inv_mem hi
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨i,rfl⟩
      have hi := IntermediateField.subset_adjoin K (Set.range u) (Set.mem_range_self i)
      rcases hv i with he|he
      · rwa [he]
      · rw [he]; exact inv_mem hi
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range v)) E := by
    rw [← he]
    exact h.isAlgebraic_field
  have : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range v)) E :=
    Algebra.IsAlgebraic.trans _ (IntermediateField.adjoin K (Set.range v)) E
  exact Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite K v h.cardinalMk_eq_trdeg.le

omit [Fintype ι] in
theorem reciprocal_derivative (δ : Derivation K L L) (t : L) (ht : t ≠ 0) :
    -(t^2) * δ (t⁻¹) = δ t := by
  rw [Derivation.leibniz_inv,smul_eq_mul]
  field_simp

variable {s l : ℕ} [DecidableEq ι]

theorem corrected_matrix (δ : Slots ι s l → Derivation K L L)
    (u v r : ι → L) (t : Fin s → L) (Z : Fin l → L)
    (he : ∀ i j, r i * δ j (v i) = δ j (u i)) :
    (∏ i, r i) * (topMatrix δ (row δ ∘ v) t Z).det =
      (topMatrix δ (row δ ∘ u) t Z).det := by
  let w : Slots ι s l → L := Sum.elim r (fun _ => 1)
  have hw : ∏ i, w i = ∏ i, r i := by simp [Fintype.prod_sum_type,w]
  rw [← hw,← Matrix.det_mul_column]
  apply congrArg Matrix.det
  ext i j
  rcases i with i|i
  · exact he i j
  · simp [w,topMatrix]

end RPH.LogForm
