module

public import RPH.LogWedge
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section


/-! Translation of the affine coordinates by Laurent polynomials over
the ground field preserves the logarithmic top form. -/
noncomputable section
namespace RPH.LogForm
variable {K L ι α : Type} [Field K] [Field L] [Algebra K L] {s l : ℕ}

section Rows
variable (δ : ι → Derivation K L L) (t : Fin s → L) (χ : (Fin s → ℤ) → L)
    (h₀ : χ 0 = 1) (hm : ∀ a b, χ (a+b) = χ a * χ b)
    (ht : ∀ i, χ (Pi.single i 1) = t i)

include h₀ hm in
theorem torus_ne_zero (b : Fin s → ℤ) : χ b ≠ 0 := by
  intro e
  have h := hm b (-b)
  simp [e,h₀] at h

include h₀ hm ht in
theorem torus_span (b : Fin s → ℤ) :
    row δ (χ b) ∈ Submodule.span L (Set.range (logRow δ ∘ t)) := by
  have hn := torus_ne_zero χ h₀ hm
  let g : (Fin s → ℤ) →+ (ι → L) :=
    { toFun := logRow δ ∘ χ
      map_zero' := by ext; simp [h₀,logRow,row]
      map_add' := fun a b => by simp only [Function.comp_apply,hm,log_mul δ (hn a) (hn b)] }
  have he : b = ∑ i, b i • (Pi.single i 1 : Fin s → ℤ) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  have hr : row δ (χ b) = χ b • g b := by
    change row δ (χ b) = χ b • logRow δ (χ b)
    rw [logRow,smul_smul,mul_inv_cancel₀ (hn b),one_smul]
  rw [hr]
  apply Submodule.smul_mem
  rw [he,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_zsmul]
  apply zsmul_mem
  change logRow δ (χ (Pi.single i 1)) ∈ _
  rw [ht]
  exact Submodule.subset_span ⟨i,rfl⟩

def shifted (Z : Fin l → L) (χ : (Fin s → ℤ) → L) (S : Finset (Fin s → ℤ))
    (q : (Fin s → ℤ) → Fin l → K) (i : Fin l) : L :=
  Z i - ∑ b ∈ S, χ b * algebraMap K L (q b i)

include h₀ hm ht in
theorem shift_span (Z : Fin l → L) (S : Finset (Fin s → ℤ))
    (q : (Fin s → ℤ) → Fin l → K) (i : Fin l) :
    row δ (Z i) - row δ (shifted Z χ S q i) ∈ Submodule.span L (Set.range (logRow δ ∘ t)) := by
  have he : row δ (Z i) - row δ (shifted Z χ S q i) =
      ∑ b ∈ S, algebraMap K L (q b i) • row δ (χ b) := by
    ext j
    simp [shifted,row,Finset.sum_apply,Algebra.smul_def]
  rw [he]
  exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (torus_span δ t χ h₀ hm ht b)
end Rows

section Matrix
variable [Fintype ι] [DecidableEq ι]

/-- Replace rows by translates along a fixed family of unchanged rows. -/
theorem det_shift (A B : Matrix ι ι L) (f : α → ι) (ha : ∀ i, A (f i) = B (f i))
    (hb : ∀ j, A j - B j ∈ Submodule.span L (Set.range (fun i => B (f i)))) :
    A.det = B.det := by
  suffices aux : ∀ S : Finset ι, (∀ j ∉ S, A j = B j) → A.det = B.det from aux .univ (by simp)
  intro S
  induction S using Finset.induction_on generalizing A with
  | empty =>
    intro h
    congr 1
    exact Matrix.ext fun i j => congrFun (h i (Finset.notMem_empty _)) j
  | @insert i S hi ih =>
    intro h
    by_cases he : A i = B i
    · apply ih A ha hb
      intro j hj
      by_cases hj' : j = i
      · exact hj' ▸ he
      exact h _ (by simp [hj,hj'])
    have hfi (j) : f j ≠ i := fun e => he (e ▸ ha j)
    have hz (x) (hx : x ∈ Submodule.span L (Set.range (fun j => B (f j)))) :
        (A.updateRow i x).det = 0 := by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j,rfl⟩ := hx
        change (A.updateRow i (B (f j))).det = 0
        rw [← ha j,Matrix.det_updateRow_eq_zero (hfi j)]
      | zero => exact Matrix.det_eq_zero_of_row_eq_zero i (by simp)
      | add _ _ _ _ h₁ h₂ => rw [Matrix.det_updateRow_add,h₁,h₂,zero_add]
      | smul _ _ _ h₁ => rw [Matrix.det_updateRow_smul,h₁,mul_zero]
    have hdet : A.det = (A.updateRow i (B i)).det := by
      calc
        _ = (A.updateRow i (A i - B i + B i)).det := by simp
        _ = _ := by rw [Matrix.det_updateRow_add,hz _ (hb i),zero_add]
    rw [hdet]
    apply ih
    · intro j
      rw [Matrix.updateRow_ne (hfi j),ha]
    · intro j
      by_cases hj : j = i
      · subst j; simp
      rw [Matrix.updateRow_ne hj]
      exact hb j
    intro j hj
    by_cases hj' : j = i
    · subst j; simp
    rw [Matrix.updateRow_ne hj']
    exact h _ (by simp [hj,hj'])
end Matrix

variable [Fintype α] [DecidableEq α]
    (δ : Slots α s l → Derivation K L L) (B : α → Slots α s l → L)
    (t : Fin s → L) (Z : Fin l → L) (χ : (Fin s → ℤ) → L)
    (h₀ : χ 0 = 1) (hm : ∀ a b, χ (a+b) = χ a * χ b)
    (ht : ∀ i, χ (Pi.single i 1) = t i)

include h₀ hm ht in
theorem translate_form (S : Finset (Fin s → ℤ)) (q : (Fin s → ℤ) → Fin l → K) :
    (topMatrix δ B t Z).det = (topMatrix δ B t (shifted Z χ S q)).det := by
  apply det_shift _ _ (fun i : Fin s => Sum.inr (Sum.inl i))
  · exact fun _ => rfl
  rintro (i|i|i)
  · change B i - B i ∈ _
    simp
  · change logRow δ (t i) - logRow δ (t i) ∈ _
    simp
  exact shift_span δ t χ h₀ hm ht Z S q i

end RPH.LogForm
