module

public import RPH.TraceScalar

@[expose] public section


/-! Height transfer to rational coefficients for a universal polynomial
whose inputs are complex conjugates of small algebraic numbers. -/
noncomputable section
open Polynomial Height
open scoped Classical
namespace RPH.Trace
open Bounds
variable {k : ℕ} {ι : Type}

def Size (p : ZPoly ι) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ (x : ι → ℂ) (v : ℝ), 0 ≤ v → (∀ i, Controlled (x i) v) →
    Controlled (ev x p) (A * (v+1))

theorem size (p : ZPoly ι) : Size p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨‖(a : ℂ)‖,by positivity,fun x v hv _ => ?_⟩
    simp only [ev,MvPolynomial.eval₂Hom_C,Int.coe_castRingHom]
    have h : Controlled (a : ℂ) ‖(a : ℂ)‖ := by
      refine ⟨(le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _),
        1,one_ne_zero,by simp,?_⟩
      simpa using isIntegral_intCast (R := ℤ) (B := ℂ) a
    exact h.mono (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left hv))
  | add p q hp hq =>
    obtain ⟨A,hA,ha⟩ := hp
    obtain ⟨B,hB,hb⟩ := hq
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    refine ⟨A+B+Real.log 2,by positivity,fun x v hv hx => ?_⟩
    rw [map_add]
    exact ((ha x v hv hx).add (by positivity) (by positivity) (hb x v hv hx)).mono
      (by linarith [mul_nonneg hl hv])
  | mul_X p i hp =>
    obtain ⟨A,hA,ha⟩ := hp
    refine ⟨A+1,by positivity,fun x v hv hx => ?_⟩
    rw [map_mul,show ev x (MvPolynomial.X i) = x i from MvPolynomial.eval₂Hom_X' ..]
    exact ((ha x v hv hx).mul (hx i)).mono (by linarith)

def complexify (Q : Family k ℚ) : Family k ℂ :=
  Q.map (MvPolynomial.map (algebraMap ℚ ℂ))

theorem complex_degree (Q : Family k ℚ) : totalDegree (complexify Q) = totalDegree Q := by
  simp only [totalDegree,complexify,support_map_of_injective _
      (MvPolynomial.map_injective _ (algebraMap ℚ ℂ).injective),coeff_map,
    MvPolynomial.totalDegree,MvPolynomial.support_map_of_injective _ (algebraMap ℚ ℂ).injective]

theorem complex_indices (Q : Family k ℚ) : coeffIndex (complexify Q) = coeffIndex Q := by
  simp only [coeffIndex,complexify,support_map_of_injective _
      (MvPolynomial.map_injective _ (algebraMap ℚ ℂ).injective),coeff_map,
    MvPolynomial.support_map_of_injective _ (algebraMap ℚ ℂ).injective]

theorem template_height (p : Template k ι) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (Q : Family k ℚ) (x : ι → ℂ) (v : ℝ),
      0 ≤ v → (∀ i, Controlled (x i) v) → applyAt p x = complexify Q →
      totalDegree Q ≤ deg p ∧ polyHeight Q ≤ H * (v + 1) := by
  let c (i : ↥(indices p)) := (p.coeff i.val.1).coeff i.val.2
  choose A hA h using fun i => size (c i)
  refine ⟨∑ i, 3*A i,Finset.sum_nonneg (fun i _ => mul_nonneg (by norm_num) (hA i)),
    fun Q x v hv hx he => ?_⟩
  have hs := indices_subset p x
  have hd := degree_bound p x
  rw [he,complex_indices] at hs
  rw [he,complex_degree] at hd
  let f : ↥(coeffIndex Q) → ↥(indices p) := fun i => ⟨i.val,hs i.property⟩
  let y (i : ↥(indices p)) := (Q.coeff i.val.1).coeff i.val.2
  refine ⟨hd,?_⟩
  rw [polyHeight,Module.finrank_self,Nat.cast_one,div_one,Finset.sum_mul]
  refine (logHeight_comp_le f y).trans ((tuple_bound y).trans (Finset.sum_le_sum fun i _ => ?_))
  have hh := h i x v hv hx
  have hg := congrArg (fun P : Family k ℂ => (P.coeff i.val.1).coeff i.val.2) he
  simp only [applyAt,complexify,coeff_map,MvPolynomial.coeff_map] at hg
  have hg' : ev x (c i) = (y i : ℂ) := hg
  rw [hg'] at hh
  rw [mul_assoc]
  exact rational_height hh (mul_nonneg (hA i) (by positivity))

end RPH.Trace
