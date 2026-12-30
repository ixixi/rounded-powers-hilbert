module

public import RPH.EdgeField
public import RPH.EdgeResult

@[expose] public section


/-! The complete one-coordinate criterion. -/
noncomputable section
open RPH.Covers RPH.Moving RPH.Series
open scoped Classical
namespace RPH.Edge

/-- Above one, an algebraic unit of degree two is automatically Pisot. -/
def Obstruction (a : ℝ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ((∃ z : ℤ, a^n = z) ∨
    (IsIntegral ℤ (a^n) ∧ IsIntegral ℤ (a^n)⁻¹ ∧ (minpoly ℚ (a^n)).natDegree = 2))

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {s : K →ₐ[ℚ] ℂ} {x : K} {a : ℝ}

theorem ratio_infinite (hx : 1 < ‖s x‖) (hs : Small s x)
    (i j : (minpoly ℚ x).rootSet K) (hne : i ≠ j) :
    ¬ IsOfFinOrder (i.val / j.val) := by
  let : Fact (((minpoly ℚ x).map (algebraMap ℚ K)).Splits) := ⟨Normal.splits inferInstance _⟩
  intro h
  obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  have hi := Rank.powers_injective (minpoly.irreducible (Algebra.IsIntegral.isIntegral _))
    s.toRingHom (principal x) hx (root_bound hs) hn
  rw [div_pow] at he
  have hj := Rank.nonzero_roots (minpoly.irreducible (Algebra.IsIntegral.isIntegral _))
    (β := principal x) (lift_nonzero hx) j
  exact hne (hi ((div_eq_one_iff_eq (pow_ne_zero n hj)).mp he))

theorem one_coordinate (he : s x = a) (ha : 1 < a) :
    BelowThreshold s x 1 ↔ ¬Obstruction a := by
  have hx := lift_norm he ha
  have hp (n : ℕ) (hn : 0 < n) : 1 < ‖s (x^n)‖ := by
    rw [map_pow,norm_pow]
    exact one_lt_pow₀ hx hn.ne'
  constructor
  · rintro hb ⟨n,hn,ho⟩
    have hh : Exceptional s x n ∧ conjugateRank s (x^n) = 1 := by
      rcases ho with ⟨z,hz⟩ | ⟨hi,hu,hd⟩
      · have he' : x^n = z := by
          apply s.injective
          change s (x^n) = s (z:K)
          rw [lift_pow he,hz,map_intCast,Complex.ofReal_intCast]
        refine ⟨⟨hn,by rw [he']; exact isIntegral_intCast _,?_⟩,integer_rank (hp n hn) z he'⟩
        exact fun σ h => (h (by rw [he',map_intCast])).elim
      · have hi' := (lift_integral (lift_pow he n)).mpr hi
        have hu' := (lift_integral (show s (x^n)⁻¹ = (↑((a^n)⁻¹):ℂ) by
          rw [map_inv₀,lift_pow he,Complex.ofReal_inv])).mpr hu
        obtain ⟨hs,-,hr⟩ := quadratic_rank (hp n hn) hi' hu'
          (by rw [lift_minpoly (lift_pow he n),hd])
        exact ⟨⟨hn,hi',hs⟩,hr⟩
    obtain ⟨h,hmin,heq⟩ := rank_at_exceptional hx hh.1
    exact (hb h hmin).ne (heq.trans hh.2).symm
  · intro ho h hmin
    obtain ⟨hn,hi,hs⟩ := hmin.1
    by_contra! hr
    have hd := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := ℚ) (x^h))
    apply ho
    refine ⟨h,hn,?_⟩
    by_cases h1 : (minpoly ℚ (x^h)).natDegree = 1
    · obtain ⟨z,hz⟩ := integer_of_degree_one hi h1
      left
      refine ⟨z,Complex.ofReal_injective ?_⟩
      rw [← lift_pow he,hz,map_intCast,Complex.ofReal_intCast]
    unfold conjugateRank at hr
    dsimp only at hr
    split at hr
    · rename_i hc
      have := salem_degree (hp h hn) hs hc
      omega
    split at hr
    · rename_i hu
      right
      refine ⟨(lift_integral (lift_pow he h)).mp hi,?_,?_⟩
      · exact (lift_integral (show s (x^h)⁻¹ = (↑((a^h)⁻¹):ℂ) by
          rw [map_inv₀,lift_pow he,Complex.ofReal_inv])).mp hu
      · rw [← lift_minpoly (lift_pow he h)]
        omega
    · omega

theorem one_failure (ha : 1 < a) (halg : IsAlgebraic ℚ a) (ho : Obstruction a) :
    Failure a 1 := by
  obtain ⟨L,_,_,f,x,he,-⟩ := Frame.exists_consecutive ha halg 1
  let := f.galois
  intro u hu
  have hn : ¬ PolyUH ℚ u := fun h =>
    (one_coordinate he ha).mp (Frame.threshold_necessary _ he ha (by decide) hu h) ho
  refine ⟨mt uh_iff.mp hn,fun h => hn (h.avoid ℚ hu),?_⟩
  unfold PolyUH at hn
  push Not at hn
  obtain ⟨T,ht,hi⟩ := hn
  exact ⟨_,extension ht,hi.mono fun _ h => Set.mem_image_of_mem _ h⟩

theorem one_criterion (ha : 1 < a) (halg : IsAlgebraic ℚ a) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (f : Frame (consecutive a 1) L),
      (f.Good ↔ ¬Obstruction a) ∧
      (FixedST L → Purity f.s → PoleBound f → EtaleSplits f.s →
        ∀ u, BoundedRounding (consecutive a 1) u →
          (¬UH ℚ u ↔ Obstruction a) ∧ (UH ℚ u ↔ Uniform (consecutive a 1)) ∧
          (UH ℚ u ↔ AllUH u)) := by
  obtain ⟨L,_,_,f,x,he,hd,ht⟩ := Covers.threshold ha halg (k := 1) (by decide)
  let := f.galois
  have hg := (geometric_test f ha (by decide) he hd).symm.trans (one_coordinate he ha)
  refine ⟨L,inferInstance,inferInstance,f,hg,fun st hp hb hs u hu => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := ht st hp hb hs u hu
  rw [one_coordinate he ha] at h₁
  exact ⟨h₁.symm.not.trans not_not,h₂,⟨fun h => h₃ (h₂.mp h),fun h => h ℚ⟩⟩

end RPH.Edge
