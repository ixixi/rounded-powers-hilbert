module

public import RPH.TraceTemplate
public import RPH.TraceHeight

@[expose] public section


/-! Uniform total-degree and absolute logarithmic height estimates for
the rational trace polynomial. No field, specialization point, or parameter
is chosen before the constants. -/
noncomputable section
open Polynomial Module Height
open scoped Classical
namespace RPH.Trace
open Conjugate Bounds
variable {k B D r : ℕ} {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
theorem normalized_monic {F : Family k K} (hm : F.Monic) : normalized F = F := by
  have hn := pivot_ne hm.ne_zero
  have h : pivot F = 1 := by
    rw [pivot, hm.leadingCoeff, MvPolynomial.coeff_one] at hn ⊢
    split
    · rfl
    · rename_i h
      exact (hn (ite_eq_right h)).elim
  rw [normalized,h,inv_one,one_smul]

theorem input_height {F : Family k K} (hm : F.Monic) (hb : finrank ℚ K ≤ B)
    (s : Fin r → Emb K ℂ) (c : K) (i : Slots k r) :
    Controlled (arguments F c s i) (B * polyHeight F + logHeight₁ c) := by
  have hf := polyHeight_nonneg F
  have hc : 0 ≤ logHeight₁ c := by positivity
  refine (embedded _ _).mono ?_
  rcases i with ⟨j,_|a⟩
  · exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hf)
  have h := normalized_bound hm.ne_zero a.1 a.2
  rw [normalized_monic hm] at h
  have he : logHeight (coeffTuple F) = (finrank ℚ K : ℝ) * polyHeight F :=
    (mul_div_cancel₀ _ (show (finrank ℚ K : ℝ) ≠ 0 from
      (Nat.cast_pos.mpr finrank_pos).ne')).symm
  rw [he] at h
  exact h.trans (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) hf) hc)

theorem product_size (k B D : ℕ) : ProductSize k B D := by
  let I := Fin (D+1) × Fin (B+1)
  let T (i : I) := traceTemplate k D i.1.val i.2.val
  choose H hH h using fun i => template_height (T i)
  let M : ℝ := 1 + ∑ i, H i
  have hM : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hH i)
  have hB : (1 : ℝ) ≤ B + 1 := le_add_of_nonneg_left (by positivity)
  refine ⟨1 + Finset.univ.sup (fun i => deg (T i)),Nat.le_add_right _ _, M * (B+1),
    one_le_mul_of_one_le_of_one_le hM hB,?_⟩
  intro K fld num F c Q hf hm hq
  obtain ⟨s,hs⟩ := model_identity hm hf.2.2.2.2 hq
  let i : I := (⟨F.natDegree,Nat.lt_succ_of_le (hf.2.2.1.trans hf.2.2.2.1)⟩,
    ⟨finrank ℚ K,Nat.lt_succ_of_le hf.1⟩)
  have hp := polyHeight_nonneg F
  have hc : 0 ≤ logHeight₁ c := by positivity
  obtain ⟨hd,hh⟩ := h i Q (arguments F c s) (B * polyHeight F + logHeight₁ c) (by positivity)
    (input_height hm hf.1 s c) ((template_at hf.2.2.2.1 c s).trans hs)
  refine ⟨hd.trans ((Finset.le_sup (f := fun j => deg (T j))
    (Finset.mem_univ i)).trans (Nat.le_add_left _ _)),hh.trans ?_⟩
  rw [mul_assoc M]
  exact mul_le_mul ((Finset.single_le_sum (f := H) (fun j _ => hH j)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))
    (by nlinarith [Nat.cast_nonneg (α := ℝ) B]) (by positivity) (zero_le_one.trans hM)

theorem reduction {a : Fin k → ℝ} (h : RationalRoots a) : RootExclusion a :=
  root_exclusion h small_basis (fun B D _ _ => product_size k B D)

end RPH.Trace
