module

public import RPH.SparseSolve

@[expose] public section


/-! Differentiating a potential gives new potentials in the same row module. -/
noncomputable section
open scoped Classical
open RPH.Laurent AddMonoidAlgebra Finset
namespace RPH.Sparse

variable {s : ℕ} {I : Type} [Fintype I] {J : I → Fin s → R s}
variable {h : R s} {q : I → R s}

/-- Each row is closed in the logarithmic frame. -/
def ClosedRows (J : I → Fin s → R s) :=
  ∀ j i k, euler i (J j k) = euler k (J j i)

/-- Differentiating the equations and subtracting cancels the original rows' derivatives. -/
theorem System.curl (H : System J h q) (hc : ClosedRows J) (i k : Fin s) :
    ∑ j, euler i (q j) * J j k = ∑ j, euler k (q j) * J j i := by
  have he := euler_comm i k h
  rw [H k,H i,map_sum,map_sum] at he
  simp only [euler_mul,sum_add_distrib] at he
  simp_rw [hc _ i k] at he
  simpa only [mul_comm (J _ _) (euler _ _)] using add_left_cancel he

theorem System.partial (H : System J h q) (hc : ClosedRows J) (ho : CanOmit J)
    (a : Fin s) (j : I) :
    ∃ r, System J (q j) r ∧ ∀ k, q k = 0 → r k = 0 := by
  obtain ⟨D,U,hD,_,_,hu⟩ := ho a j
  let b (k : I) := ∑ i, U i * euler i (q k)
  have he (i : Fin s) : D * euler i (q j) = ∑ k, b k * J k i := by
    rw [mul_comm, ← extract hu (fun k => euler i (q k))]
    simp_rw [H.curl hc i,mul_sum]
    rw [sum_comm]
    simp only [b,sum_mul,mul_assoc]
  obtain ⟨r,hr,hr'⟩ := clear ho hD _ b he
  refine ⟨r,hr',fun k hk => mul_left_cancel₀ hD ?_⟩
  rw [← hr]
  simp [b,hk]

end RPH.Sparse
