module

public import RPH.GapDefs

@[expose] public section


/-! Integer traces and the finite set of floor errors. -/
noncomputable section
open Polynomial Filter Finset RPH.Edge
open scoped Classical Topology
namespace RPH.SimplePrime.Gap

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {x : K} {β : ℝ}

theorem tr_cast (hi : IsIntegral ℤ x) (n : ℕ) :
    (tr x n : K) = ∑ i : Roots x, i.val ^ n := by
  let : Fact (((minpoly ℚ x).map (algebraMap ℚ K)).Splits) := ⟨Normal.splits inferInstance _⟩
  have hp := minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := ℚ) x)
  have h : ∃ z : ℤ, (z : K) = ∑ i : Roots x, i.val ^ n := by
    apply Rank.fixed_integer
    · exact IsIntegral.sum _ fun i _ =>
        (Rank.integral_roots hp (β := principal x) hi i).pow _
    intro σ
    rw [map_sum]
    simpa only [Gal.galActionHom_restrict,map_pow] using Equiv.sum_comp
      (Gal.galActionHom (minpoly ℚ x) K (Gal.restrict (minpoly ℚ x) K σ))
      (fun i : Roots x => i.val ^ n)
  rw [tr,dite_eq_left h]
  exact h.choose_spec

variable (s : K →ₐ[ℚ] ℂ) (he : s x = (β : ℂ))

include he in
theorem tr_error (hi : IsIntegral ℤ x) (n : ℕ) :
    (tr x n : ℂ) - (β : ℂ)^n = ∑ i ∈ univ.erase (principal x), s i.val ^ n := by
  have ht := congrArg s (tr_cast hi n)
  rw [map_intCast,map_sum] at ht
  simp_rw [map_pow] at ht
  rw [ht,← sum_erase_add _ _ (mem_univ (principal x))]
  change _ + s x ^ n - _ = _
  rw [he,add_sub_cancel_right]

include he in
theorem b_finite (ht : Main.Pisot β ∨ Main.Salem β) : (Set.range (b β x)).Finite := by
  have hi : IsIntegral ℤ x := (lift_integral he).mpr (ht.elim (·.2.1) (·.2.1))
  have hx : 1 < β := ht.elim (·.1) (·.1)
  have hs : Small s x := ht.elim
    (fun h => ((Main.types he hx).1.mp h).2.1) (fun h => ((Main.types he hx).2.mp h).2.1)
  let T := univ.erase (principal x)
  apply (Set.finite_Icc (-(T.card : ℤ)-1) (T.card : ℤ)).subset
  rintro _ ⟨n,rfl⟩
  have hb : |(tr x n : ℝ) - β^n| ≤ T.card := by
    rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_intCast,
      Complex.ofReal_pow,tr_error s he hi]
    apply (norm_sum_le _ _).trans
    have h := sum_le_card_nsmul T (fun i => ‖s i.val ^ n‖) 1 (fun i h => by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (root_bound hs i (mem_erase.mp h).1))
    simpa only [nsmul_eq_mul,mul_one] using h
  obtain ⟨h₁,h₂⟩ := abs_le.mp hb
  have h₃ := Int.floor_le (β ^ n)
  have h₄ := Int.lt_floor_add_one (β ^ n)
  rw [Set.mem_Icc,b]
  constructor <;> apply (Int.cast_le (R := ℝ)).mp <;> push_cast <;> linarith

include he in
theorem pisot_small (hp : Main.Pisot β) (i : Roots x) (hi : i ≠ principal x) :
    ‖s i.val‖ < 1 := by
  obtain ⟨σ,hσ⟩ := conjugate x i
  exact hp.2.2 _ ((Main.all_roots he).mpr ⟨σ,congrArg s hσ.symm⟩)
    (fun h => hi (Subtype.ext (s.injective (h.trans he.symm))))

include he in
theorem b_pisot (hp : Main.Pisot β) : ∀ᶠ n in atTop, b β x n = 0 ∨ b β x n = -1 := by
  have h := tendsto_finsetSum (f := fun i : Roots x => fun n : ℕ => s i.val ^ n)
    (a := fun _ => 0) (univ.erase (principal x))
    (fun i hi => tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (pisot_small s he hp i (mem_erase.mp hi).1))
  rw [sum_const_zero] at h
  filter_upwards [h.norm.eventually (gt_mem_nhds (by simp : ‖(0 : ℂ)‖ < 1))] with n hn
  have hb : |(tr x n : ℝ) - β^n| < 1 := by
    rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_intCast,
      Complex.ofReal_pow,tr_error s he ((lift_integral he).mpr hp.2.1)]
    exact hn
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hb
  have h₃ := Int.floor_le (β ^ n)
  have h₄ := Int.lt_floor_add_one (β ^ n)
  have hl : -2 < b β x n := by
    apply (Int.cast_lt (R := ℝ)).mp
    unfold b
    push_cast
    linarith
  have hu : b β x n < 1 := by
    apply (Int.cast_lt (R := ℝ)).mp
    unfold b
    push_cast
    linarith
  omega

end RPH.SimplePrime.Gap
