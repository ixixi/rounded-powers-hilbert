module

public import RPH.FactorConjugates

@[expose] public section


/-! A finite list of integral products bounds the degree and height of
the norm of a normalized polynomial, uniformly in its coefficient field. -/
noncomputable section
open Polynomial Module Height
open scoped Classical
namespace RPH.Factor
open Conjugate Trace Bounds
variable {k B D r : ℕ} {K : Type} [Field K] [NumberField K]

def normTemplate (k D r : ℕ) : Template k (Slots k r) :=
  ∏ i : Fin r, (input k D).map (MvPolynomial.map (Trace.rename k r i))

theorem normTemplate_at {F : Family k K} (hd : totalDegree F ≤ D) (s : Fin r → Emb K ℂ) :
    applyAt (normTemplate k D r) (arguments F 0 s) =
      ∏ i, F.map (MvPolynomial.map (s i).toRingHom) := by
  rw [applyAt,normTemplate,Polynomial.map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Polynomial.map_map]
  have hm : (MvPolynomial.map (ev (arguments F 0 s))).comp
      (MvPolynomial.map (σ := Fin k) (Trace.rename k r i)) =
      (MvPolynomial.map (s i).toRingHom).comp (MvPolynomial.map (ev (coordinates F))) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply,MvPolynomial.map_C]
      exact congrArg MvPolynomial.C (DFunLike.congr_fun (rename_at F 0 s i) a)
    intro a
    simp
  rw [hm,← Polynomial.map_map,show
    (input k D).map (MvPolynomial.map (ev (coordinates F))) = F from apply_input F hd]

theorem normInput_height {F : Family k K} (hf : F ≠ 0) (hb : finrank ℚ K ≤ B)
    (s : Fin r → Emb K ℂ) (i : Slots k r) :
    Controlled (arguments (normalized F) 0 s i) (B * polyHeight F) := by
  have hp := polyHeight_nonneg F
  refine (embedded _ _).mono ?_
  rcases i with ⟨j,_|a⟩
  · simpa [logHeight₁_zero] using (mul_nonneg (Nat.cast_nonneg B) hp)
  have h := normalized_bound hf a.1 a.2
  have he : logHeight (coeffTuple F) = (finrank ℚ K : ℝ) * polyHeight F :=
    (mul_div_cancel₀ _ (show (finrank ℚ K : ℝ) ≠ 0 from
      (Nat.cast_pos.mpr finrank_pos).ne')).symm
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) hp)

theorem norm_bounds (k B D : ℕ) :
    ∃ D' : ℕ, 1 ≤ D' ∧ ∃ H : ℝ, 1 ≤ H ∧
      ∀ (K : Type) [Field K] [NumberField K] (A : Params k K),
      finrank ℚ K ≤ B → A.totalDegree ≤ D → A ≠ 0 →
      ∃ Q : Params k ℚ, Q ≠ 0 ∧ Q.totalDegree ≤ D' ∧
        polyHeight (C Q) ≤ H * (polyHeight (C A) + 1) ∧
        ∀ z : Fin k → ℤ, MvPolynomial.eval (fun i => (z i : K)) A = 0 →
          MvPolynomial.eval (fun i => (z i : ℚ)) Q = 0 := by
  let T (i : Fin (B+1)) := normTemplate k D i.val
  choose H hH h using fun i => template_height (T i)
  let M : ℝ := 1 + ∑ i, H i
  have hM : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hH i)
  have hB : (1 : ℝ) ≤ B + 1 := le_add_of_nonneg_left (by positivity)
  refine ⟨1 + Finset.univ.sup (fun i => deg (T i)),Nat.le_add_right _ _, M * (B+1),
    one_le_mul_of_one_le_of_one_le hM hB,?_⟩
  intro K fld num A hb hd ha
  have hn : C A ≠ 0 := C_ne_zero.mpr ha
  let P : Params k K := (pivot (C A))⁻¹ • A
  have he : normalized (C A) = C P := smul_C _ _
  have hp : P ≠ 0 := smul_ne_zero (inv_ne_zero (pivot_ne hn)) ha
  obtain ⟨Q,hq⟩ := conjugates_rational P
  obtain ⟨s,hs⟩ := conjugates_model hq
  rw [← he] at hs
  let i : Fin (B+1) := ⟨finrank ℚ K,Nat.lt_succ_of_le hb⟩
  have hu := polyHeight_nonneg (C A)
  have ht := (normalized_degree hn).trans_le ((degree_C A).trans_le hd)
  obtain ⟨hd',hh⟩ := h i (C Q) (arguments (normalized (C A)) 0 s) (B * polyHeight (C A))
    (by positivity) (normInput_height hn hb s) ((normTemplate_at ht s).trans hs)
  rw [Bounds.degree_C] at hd'
  refine ⟨Q,?_,hd'.trans ((Finset.le_sup (f := fun j => deg (T j))
    (Finset.mem_univ i)).trans (Nat.le_add_left _ _)),hh.trans ?_,?_⟩
  · intro h0
    exact conjugates_ne hp (by rw [← hq,h0,map_zero])
  · rw [mul_assoc M]
    exact mul_le_mul ((Finset.single_le_sum (f := H) (fun j _ => hH j)
        (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))
      (by nlinarith [Nat.cast_nonneg (α := ℝ) B]) (by positivity) (zero_le_one.trans hM)
  intro z hz
  exact conjugates_zero hq (by simp only [P,MvPolynomial.smul_eq_C_mul,map_mul,hz,mul_zero])

end RPH.Factor
