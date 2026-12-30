module

public import RPH.CenterUniform
public import RPH.IrreducibleRoots

@[expose] public section


/-! The negation of the uniform bound for irreducible rational equations
produces an actual increasing sequence. Scalar normalization preserves
irreducibility and every selected rational root. -/
noncomputable section
open Filter Polynomial Height RPH.Bounds
open scoped Classical Topology
namespace RPH.Series
variable {k D : ℕ} {a : ℕ → Fin k → ℝ}

def samples (a : ℕ → Fin k → ℝ) (D : ℕ) (m : ℕ → ℕ) (z : ℕ → Fin k → ℤ)
    (Q : ℕ → Family k ℚ) (y : ℕ → ℚ) : Prop :=
  StrictMono m ∧ Sublinear m (fun n => logErrorAt a (m n) (z n)) ∧
  (∀ n, totalDegree (Q n) ≤ D) ∧
  (∀ i, Sublinear m (fun n => logHeight₁ (coordinates (Q n) i))) ∧
  (∀ n, 2 ≤ (Q n).natDegree) ∧ (∀ n, Irreducible (generic (Q n))) ∧
  ∀ n, (specialize (Q n) (z n)).IsRoot (y n)

theorem norm_irr {F : Family k ℚ} (hi : Irreducible (generic F)) :
    Irreducible (generic (normalized F)) := by
  have hf : F ≠ 0 := fun h => hi.ne_zero (by simp [h,generic])
  have hc := inv_ne_zero (pivot_ne hf)
  rw [generic,normalized,scalar,Polynomial.map_mul,map_C]
  refine (irreducible_isUnit_mul (isUnit_C.mpr (isUnit_iff_ne_zero.mpr ?_))).mpr hi
  exact fun h => hc (MvPolynomial.C_injective (Fin k) ℚ
    ((IsFractionRing.injective _ _ (h.trans (map_zero _).symm)).trans (map_zero _).symm))

theorem norm_spec {F : Family k ℚ} {z : Fin k → ℤ} {y : ℚ}
    (hy : (specialize F z).IsRoot y) : (specialize (normalized F) z).IsRoot y := by
  rw [normalized,scalar,specialize,Polynomial.map_mul]
  exact hy.dvd (dvd_mul_left _ _)

abbrev Observation (k : ℕ) := ℕ × (Fin k → ℤ) × Family k ℚ × ℚ

theorem counterexample (h : ¬ IrreducibleRootsAt a) :
    ∃ D m z Q y, samples a D m z Q y := by
  unfold IrreducibleRootsAt at h
  push Not at h
  obtain ⟨D,hD,h⟩ := h
  let P (j : ℕ) (x : Observation k) :=
    2 ≤ x.2.2.1.natDegree ∧ totalDegree x.2.2.1 ≤ D ∧
    Irreducible (generic x.2.2.1) ∧
    logErrorAt a x.1 x.2.1 + polyHeight x.2.2.1 ≤ (1 / ((j : ℝ)+1)) * x.1 ∧
    (specialize x.2.2.1 x.2.1).IsRoot x.2.2.2
  have hh (j N : ℕ) : ∃ x : Observation k, N < x.1 ∧ P j x := by
    obtain ⟨m,⟨z,Q,hq,hd,hi,hc,y,hy⟩,hm⟩ :=
      ((h (1 / ((j : ℝ)+1)) (by positivity)).and_eventually (eventually_gt_atTop N)).exists
    exact ⟨(m,z,Q,y),hm,hq,hd,hi,hc,hy⟩
  obtain ⟨x,hx,hx'⟩ := diagonal Prod.fst P hh
  let m j := (x j).1
  let z j := (x j).2.1
  let F j := (x j).2.2.1
  have h₁ (j) := logErrorAt_nonneg a (m j) (z j)
  have h₂ (j) := polyHeight_nonneg (F j)
  have h₃ (j) : F j ≠ 0 := ne_zero_of_natDegree_gt
    (Nat.lt_of_lt_of_le (by decide : 0 < 2) (hx' j).2.1)
  have hc : Sublinear m (fun j => logErrorAt a (m j) (z j) + polyHeight (F j)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat ?_ ?_
    · exact fun j => div_nonneg (add_nonneg (h₁ j) (h₂ j)) (by positivity)
    · exact fun j => (div_le_iff₀ (by exact_mod_cast (hx' j).1 :
        (0 : ℝ) < (x j).1)).mpr (hx' j).2.2.2.2.1
  refine ⟨D,m,z,fun j => normalized (F j),fun j => (x j).2.2.2,hx,
    hc.mono h₁ (fun j => le_add_of_nonneg_right (h₂ j)),?_,?_,?_,
    fun j => norm_irr (hx' j).2.2.2.1,fun j => norm_spec (hx' j).2.2.2.2.2⟩
  · exact fun j => (normalized_degree (h₃ j)).le.trans (hx' j).2.2.1
  · intro i
    refine hc.mono (fun j => by positivity) (fun j => ?_)
    refine le_trans ?_ (le_add_of_nonneg_left (h₁ j))
    simpa [polyHeight,coordinates] using normalized_bound (h₃ j) i.1 i.2
  · intro j
    rw [normalized_nat (h₃ j)]
    exact (hx' j).2.1

end RPH.Series
