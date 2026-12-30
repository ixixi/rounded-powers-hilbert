module

public import RPH.CoeffDegree

@[expose] public section


/-! Only degrees j with h not dividing j*c impose a condition
on rational rows at the residue c. -/
noncomputable section
open scoped Classical
open IntermediateField Module
namespace RPH.Coeff
variable {J k h : ℕ} {X : ℝ}

def restrictions (A : Fin J → Fin k → ℚ) (h c : ℕ) :
    Matrix {j : Fin J // ¬ h ∣ (j.val+1)*c} (Fin k) ℚ :=
  Matrix.of fun j i => A j.val i

theorem rational_space (hX : 1 < X) (ha : IsAlgebraic ℚ X) (hm : First X h)
    (A : Fin J → Fin k → ℚ) (c : ℕ) :
    space X (rationalMatrix A) h c = LinearMap.ker (restrictions A h c).mulVecLin := by
  ext l
  have rat (q : ℚ) : (q:ℝ) ∈ ℚ⟮X^h⟯ := by simp
  have e (j : Fin J) : ∑ i, (l i : ℝ) * rationalMatrix A j i = ↑(∑ i, A j i * l i) := by
    simp [rationalMatrix,mul_comm]
  rw [mem_space,LinearMap.mem_ker,funext_iff]
  simp only [e, Matrix.mulVecLin_apply,Matrix.mulVec, dotProduct,restrictions,Matrix.of_apply,
    Pi.zero_apply]
  constructor
  · intro H j
    by_contra hn
    apply j.property
    rw [← power_mem_iff hX ha hm]
    have hq : ((∑ i, A j.val i * l i : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hn
    have h₁ := div_mem (H j.val) (rat (∑ i, A j.val i * l i))
    rwa [mul_div_cancel_left₀ _ hq] at h₁
  · intro H j
    by_cases hj : h ∣ (j.val + 1)*c
    · exact mul_mem (rat _) ((power_mem_iff hX ha hm _).mpr hj)
    · simp [H ⟨j,hj⟩]

theorem rational_rank (hX : 1 < X) (ha : IsAlgebraic ℚ X) (hm : First X h)
    (A : Fin J → Fin k → ℚ) (c : ℕ) :
    finrank ℚ (space X (rationalMatrix A) h c) = k - (restrictions A h c).rank := by
  rw [rational_space hX ha hm, Matrix.rank]
  have hh := (restrictions A h c).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_fin] at hh
  omega

end RPH.Coeff
