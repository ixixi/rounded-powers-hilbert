module

public import RPH.FactorGeneric

@[expose] public section


/-! A failure of rational nonvanishing supplies normalized polynomials
whose scalar coefficients have sublinear height in the actual time. -/
noncomputable section
open Filter Polynomial Height
open scoped Classical Topology
namespace RPH.Factor
open Series Bounds
variable {k : ℕ} {a : Fin k → ℝ} {K : Type} [Field K] [NumberField K]

theorem rational_nonzero {f : Frame a K} (hcap : Captures f.localFrame) : RationalNonzero a := by
  by_contra h
  unfold RationalNonzero at h
  push Not at h
  obtain ⟨D,_,h⟩ := h
  let P (j : ℕ) (x : ℕ × (Fin k → ℤ) × Params k ℚ) :=
    x.2.2.totalDegree ≤ D ∧ x.2.2 ≠ 0 ∧
    logError a x.1 x.2.1 + polyHeight (C x.2.2) ≤ (1 / ((j : ℝ)+1)) * x.1 ∧
    MvPolynomial.eval (fun i => (x.2.1 i : ℚ)) x.2.2 = 0
  have hh (j N : ℕ) : ∃ x, N < x.1 ∧ P j x := by
    obtain ⟨m,⟨z,Q,hd,hq,hc,hy⟩,hm⟩ :=
      ((h (1 / ((j : ℝ)+1)) (by positivity)).and_eventually (eventually_gt_atTop N)).exists
    exact ⟨(m,z,Q),hm,hd,hq,hc,hy⟩
  obtain ⟨x,hx,hx'⟩ := diagonal Prod.fst P hh
  let m j := (x j).1
  let z j := (x j).2.1
  let A j := (x j).2.2
  let Q (j : ℕ) := (pivot (C (A j)))⁻¹ • A j
  have he (j) : normalized (C (A j)) = C (Q j) := smul_C _ _
  have hn (j) : C (A j) ≠ 0 := C_ne_zero.mpr (hx' j).2.2.1
  have h₁ (j) := logError_nonneg a (m j) (z j)
  have h₂ (j) := polyHeight_nonneg (C (A j))
  have hc : Sublinear m (fun j => logError a (m j) (z j) + polyHeight (C (A j))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat ?_ ?_
    · exact fun j => div_nonneg (add_nonneg (h₁ j) (h₂ j)) (by positivity)
    · exact fun j => (div_le_iff₀ (by exact_mod_cast (hx' j).1 :
        (0 : ℝ) < (x j).1)).mpr (hx' j).2.2.2.1
  have hD (j) : totalDegree (C (Q j)) ≤ D := by
    rw [← he,normalized_degree (hn j),Bounds.degree_C]
    exact (hx' j).2.1
  have hQ (j) : Q j ≠ 0 := smul_ne_zero (inv_ne_zero (pivot_ne (hn j))) (hx' j).2.2.1
  have hp (i) : Sublinear m (fun j => logHeight₁ (coordinates (C (Q j)) i)) := by
    refine hc.mono (fun j => by positivity) (fun j => ?_)
    refine le_trans ?_ (le_add_of_nonneg_left (h₁ j))
    rw [← he]
    simpa [polyHeight,coordinates] using normalized_bound (hn j) i.1 i.2
  obtain ⟨t,_,ht⟩ := nonzero_subsequence hcap hx
    (hc.mono h₁ (fun j => le_add_of_nonneg_right (h₂ j))) hD hQ hp
  obtain ⟨j,hj⟩ := ht.exists
  have hz : MvPolynomial.eval (fun i => (z (t j) i : ℚ)) (A (t j)) = 0 :=
    (hx' (t j)).2.2.2.2
  exact hj (by simp only [Q,MvPolynomial.smul_eq_C_mul,map_mul,hz,mul_zero])

end RPH.Factor
