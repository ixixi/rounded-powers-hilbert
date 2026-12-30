module

public import RPH.SimplePrimeEvalGerm

@[expose] public section


/-! Uniformly bounded integer polynomials and their small coefficients. -/
noncomputable section
open Filter NumberField Height RPH.Projection RPH.Parameters RPH.Series RPH.Bounds
open RPH.GenericGerms RPH.GenericBack RPH.GenericLaurent RPH.GenericIndependence
open scoped Classical
namespace RPH.SimplePrime
variable {k p l c D : ℕ} {a : ℕ → Fin k → ℝ} {K : Type} [Field K]

theorem squarefree_descend {L : Type} [Field L] (σ : K →+* L)
    (G : Params k K) (h : Squarefree (MvPolynomial.map σ G)) : Squarefree G := by
  intro Q hQ
  have hu := h _ (by rw [← map_mul]; exact map_dvd (MvPolynomial.map σ) hQ :
    MvPolynomial.map σ Q * MvPolynomial.map σ Q ∣ MvPolynomial.map σ G)
  obtain ⟨hc,hh⟩ := MvPolynomial.isUnit_iff.mp hu
  apply MvPolynomial.isUnit_iff.mpr
  constructor
  · rw [MvPolynomial.coeff_map] at hc
    exact isUnit_iff_ne_zero.mpr (fun hz => hc.ne_zero (by rw [hz,map_zero]))
  intro i hi
  have hn := isNilpotent_iff_eq_zero.mp (hh i hi)
  rw [MvPolynomial.coeff_map] at hn
  exact isNilpotent_iff_eq_zero.mpr ((map_eq_zero_iff σ σ.injective).mp hn)

theorem squarefree_over (K : Type) [Field K] [NumberField K]
    (G : MvPolynomial (Fin k) ℤ)
    (h : Squarefree (MvPolynomial.map (algebraMap ℤ (AlgebraicClosure ℚ)) G)) :
    Squarefree (MvPolynomial.map (algebraMap ℤ K) G) := by
  let σ : K →+* AlgebraicClosure ℚ := (IsAlgClosed.lift (R := ℚ)).toRingHom
  apply squarefree_descend σ
  rw [MvPolynomial.map_map,Subsingleton.elim (σ.comp _) (algebraMap ℤ (AlgebraicClosure ℚ))]
  exact h

theorem integer_box (K : Type) [Field K] [NumberField K]
    {G : MvPolynomial (Fin k) ℤ} (hd : G.totalDegree ≤ D) :
    (MvPolynomial.map (algebraMap ℤ K) G).support ⊆ box k D := by
  have hi : Function.Injective (algebraMap ℤ K) := Int.cast_injective
  apply Bounds.mem_box
  rw [MvPolynomial.totalDegree,MvPolynomial.support_map_of_injective G hi]
  exact hd

theorem coeff_height (K : Type) [Field K] [NumberField K] {G : ℕ → MvPolynomial (Fin k) ℤ}
    (hx : ∀ i, Sublinear id (fun n => Real.log (max |((G n).coeff i : ℝ)| 1)))
    {M : ℕ} (hM : 0 < M) {m : ℕ → ℕ} (hm : StrictMono m) (c : ℕ) (i : Fin k →₀ ℕ) :
    Sublinear m (fun n => logHeight₁ ((MvPolynomial.map (algebraMap ℤ K)
      (G (M*m n+c))).coeff i)) := by
  have ht : StrictMono (fun n => M*m n+c) :=
    fun _ _ h => Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (hm h) hM) _
  apply Small.rescale (c := c) hM hm.tendsto_atTop (fun _ => Parameters.log_nonneg _)
  simp only [MvPolynomial.coeff_map,eq_intCast,Small.int_cast_height K,Small.int_height]
  exact ((hx i).restrict ht).const_mul (Module.finrank ℚ K)

end RPH.SimplePrime
