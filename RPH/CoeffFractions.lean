module

public import RPH.CoeffRational
public import RPH.CenterShift

@[expose] public section


/-! Polynomial parts at infinity and arbitrary values at initial poles. -/
noncomputable section
open scoped Classical Topology
open Polynomial Filter
namespace RPH.Coeff
variable {k J : ℕ} {X : ℝ} {F : Type} [Field F] [Algebra F ℝ]

def parts (J : ℕ) (P : Fin k → Polynomial F) (j : Fin J) (i : Fin k) : ℝ :=
  algebraMap F ℝ ((P i).coeff (j.val + 1))

theorem parts_alg [Algebra ℚ F] [IsScalarTower ℚ F ℝ] [Algebra.IsAlgebraic ℚ F]
    (J : ℕ) (P : Fin k → Polynomial F) (j : Fin J) (i : Fin k) :
    IsAlgebraic ℚ (parts J P j i) :=
  ((Algebra.IsAlgebraic.isAlgebraic ((P i).coeff (j.val + 1))).isIntegral.map
    (IsScalarTower.toAlgHom ℚ F ℝ)).isAlgebraic

theorem parts_rat (J : ℕ) (P : Fin k → Polynomial ℚ) :
    parts J P = positiveCoeffs J P := by
  funext j i
  simp [parts,positiveCoeffs,rationalMatrix]

theorem eval_part (X : ℝ) (P : Fin k → Polynomial F) (hp : ∀ i, (P i).natDegree ≤ J)
    (m : ℕ) (i : Fin k) :
    aeval (X^m) (P i) = center X (parts J P) m i + algebraMap F ℝ ((P i).coeff 0) := by
  rw [aeval_def,eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (hp i)),Finset.sum_range_succ',
    ← Fin.sum_univ_eq_sum_range]
  simp [center,parts,← pow_mul,mul_comm m]

theorem proper (hx : 1 < X) (s q : Polynomial F) (hq : q ≠ 0) :
    Tendsto (fun m : ℕ => aeval (X^m) s / aeval (X^m) q - aeval (X^m) (s/q))
      atTop (𝓝 0) := by
  let ι := algebraMap F ℝ
  have hdeg : ((s%q).map ι).degree < (q.map ι).degree := by
    rw [degree_map_eq_of_injective ι.injective,degree_map_eq_of_injective ι.injective]
    exact degree_mod_lt s hq
  have hlim := (div_tendsto_atTop_zero_of_degree_lt _ _ hdeg).comp
    (tendsto_pow_atTop_atTop_of_one_lt hx)
  have hq' : q.map ι ≠ 0 := by
    intro h
    exact hq ((map_injective ι ι.injective) (h.trans (Polynomial.map_zero _).symm))
  apply hlim.congr'
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hx).eventually
    (eventually_atTop_not_isRoot _ hq')] with m hm
  have he : aeval (X^m) q ≠ 0 := by
    simpa [IsRoot.def,eval_map,aeval_def,ι] using hm
  have hdiv := congrArg (aeval (X^m)) (EuclideanDomain.mod_add_div s q)
  rw [map_add,map_mul] at hdiv
  change eval (X^m) ((s%q).map ι) / eval (X^m) (q.map ι) = _
  rw [eval_map,eval_map]
  change aeval (X^m) (s%q) / aeval (X^m) q = _
  rw [← hdiv, add_div, mul_div_cancel_left₀ _ he,add_sub_cancel_right]

theorem poles (hX : 1 < X) (q : Polynomial F) (hq : q ≠ 0) :
    ∀ᶠ m : ℕ in atTop, aeval (X^m) q ≠ 0 := by
  let ι := algebraMap F ℝ
  have hq' : q.map ι ≠ 0 := by
    intro h
    exact hq ((map_injective ι ι.injective) (h.trans (Polynomial.map_zero _).symm))
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hX).eventually
    (eventually_atTop_not_isRoot _ hq')] with m hm
  simpa [IsRoot.def,eval_map,aeval_def,ι] using hm

theorem bounded_fractions (hX : 1 < X) (s q : Fin k → Polynomial F)
    (hq : ∀ i, q i ≠ 0) (hp : ∀ i, (s i / q i).natDegree ≤ J)
    (w : ℕ → Fin k → ℝ)
    (hw : ∀ m i, aeval (X^m) (q i) ≠ 0 →
       w m i = aeval (X^m) (s i) / aeval (X^m) (q i)) :
    BoundedDiff w (center X (parts J (fun i => s i / q i))) := by
  let P := fun i => s i / q i
  have H (i : Fin k) : ∃ B : ℝ, ∀ m, |w m i - center X (parts J P) m i| ≤ B := by
    have hlim : Tendsto (fun m => w m i - aeval (X^m) (P i)) atTop (𝓝 0) := by
      apply (proper hX (s i) (q i) (hq i)).congr'
      filter_upwards [poles hX (q i) (hq i)] with m hm
      simp only [hw m i hm,P]
    obtain ⟨B,hB⟩ := hlim.abs.bddAbove_range
    refine ⟨B + |algebraMap F ℝ ((P i).coeff 0)|,fun m => ?_⟩
    have ht := (abs_sub_le (w m i) (aeval (X^m) (P i)) (center X (parts J P) m i)).trans
      (add_le_add (hB (Set.mem_range_self m)) le_rfl)
    simpa [eval_part X P hp] using ht
  choose B hB using H
  obtain ⟨D,hD⟩ := Finite.exists_le B
  exact ⟨D,fun m i => (hB i m).trans (hD i)⟩

end RPH.Coeff
