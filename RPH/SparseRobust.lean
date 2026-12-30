module

public import RPH.SparseRobustClear
public import RPH.SparseSpare

@[expose] public section


/-! Logarithmic independence and directional differentiation in a
saturated row module. -/
noncomputable section
open scoped Classical nonZeroDivisors
open RPH.Laurent Finset
namespace RPH.Sparse

variable {s d : ℕ} {J : Fin d → Fin s → R s}

/-- Solve over the fraction field and clear a single denominator. -/
theorem Robust.combine (hr : Robust J) (w : Fin d → R s) :
    ∃ (D : R s) (U : Fin s → R s), D ≠ 0 ∧ ∀ j, ∑ i, U i * J j i = D * w j := by
  let φ := IsScalarTower.toAlgHom ℂ (R s) (Fr s)
  have h : Enough (s-1) (vv φ) :=
    fun t ht => (Nat.sub_le s 1).trans (enough_fraction s t ht)
  obtain ⟨u,hu⟩ := rows_combo (fun i j => φ (J j i)) (hr _ φ h) (fun j => φ (w j))
  obtain ⟨D,hD⟩ := IsLocalization.exist_integer_multiples_of_finite (R s)⁰ u
  have hx (i) : ∃ x, φ x = φ D.val * u i := by
    obtain ⟨x,hx⟩ := hD i
    exact ⟨x,hx.trans (Algebra.smul_def D.val _)⟩
  choose U hU using hx
  refine ⟨D,U,nonZeroDivisors.ne_zero D.property,fun j => ?_⟩
  apply (show Function.Injective φ from IsFractionRing.injective _ _)
  simp only [map_sum,map_mul,hU,mul_assoc,← mul_sum,hu]

theorem Robust.independent (hr : Robust J) (f : Fin d → R s)
    (hf : ∀ j, grad (f j) = J j) : AlgebraicIndependent ℂ f := by
  apply algebraicIndependent_of_finite_type' (algebraMap ℂ (R s)).injective
  intro S _ _ j hj hh
  obtain ⟨D,U,hD,hu⟩ := hr.combine (fun k => if k = j then 1 else 0)
  let W : Submodule (R s) (Fin s → R s) := {
    carrier := {v | ∑ i, U i * v i = 0}
    zero_mem' := by simp
    add_mem' := by
      intro x y hx hy
      simp only [Set.mem_ofPred_eq,Pi.add_apply,mul_add,sum_add_distrib] at *
      rw [hx,hy,add_zero]
    smul_mem' := by
      intro c x hx
      simp only [Set.mem_ofPred_eq,Pi.smul_apply,smul_eq_mul] at *
      simp_rw [mul_left_comm (U _) c,← mul_sum,hx,mul_zero] }
  have hm : ∀ x ∈ f '' S, grad x ∈ W := by
    rintro _ ⟨k,hk,rfl⟩
    rw [hf]
    change ∑ i, U i * J k i = 0
    rw [hu,ite_eq_right (show k ≠ j by rintro rfl; contradiction),mul_zero]
  obtain ⟨b,hb,hb'⟩ := grad_alg (fun _ hx => grad_adjoin hm hx) _ hh
  rw [hf] at hb'
  change ∑ i, U i * (b * J j i) = 0 at hb'
  simp only [mul_left_comm (U _) b,← mul_sum,hu,ite_true,mul_one] at hb'
  exact mul_ne_zero hb hD hb'

theorem euler_dotQ (i : Fin s) (q : Fin d → R s) (v : Fin d → ℂ) :
    euler i (dotQ q v) = dotQ (fun j => euler i (q j)) v := by
  simp only [dotQ,map_sum,euler_mul,euler_const,mul_zero,zero_add]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

theorem System.direction {h : R s} {q : Fin d → R s} (H : System J h q)
    (hr : Robust J) (hc : ClosedRows J) (v : Fin d → ℂ) :
    ∃ r, System J (dotQ q v) r ∧ ∀ w, dotQ q w = 0 → dotQ r w = 0 := by
  obtain ⟨D,U,hD,hu⟩ := hr.combine (fun j => algebraMap ℂ (R s) (v j))
  let b (j : Fin d) := ∑ k, U k * euler k (q j)
  have he (i : Fin s) : D * euler i (dotQ q v) = ∑ j, b j * J j i := by
    calc
      _ = ∑ k, U k * ∑ j, euler i (q j) * J j k := by
        rw [euler_dotQ]
        simp only [dotQ,mul_sum]
        rw [sum_comm (s := (univ : Finset (Fin s)))]
        simp_rw [mul_left_comm (U _) (euler _ _),← mul_sum,hu,mul_left_comm (euler _ _) D]
        rw [mul_sum]
      _ = _ := by
        simp_rw [H.curl hc i,mul_sum]
        rw [sum_comm]
        simp only [b,sum_mul,mul_assoc]
  obtain ⟨r,hr,hr'⟩ := hr.clear hD _ b he
  refine ⟨r,hr',fun w hw => mul_left_cancel₀ hD ?_⟩
  calc
    _ = ∑ k, U k * euler k (dotQ q w) := by
      simp_rw [euler_dotQ]
      simp only [dotQ,mul_sum,← mul_assoc,← hr]
      rw [sum_comm (s := (univ : Finset (Fin s)))]
      simp only [b,sum_mul]
    _ = _ := by simp [hw]

end RPH.Sparse
