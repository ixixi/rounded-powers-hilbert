module

public import RPH.EdgeRank
public import RPH.Survivors

@[expose] public section


/-! Integral conjugate sums at even times, with a uniform estimate
for all of the rounded coordinates. -/
noncomputable section
open scoped Classical
open Polynomial Finset
namespace RPH.Boundary
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {x : K} {s : K →ₐ[ℚ] ℂ} {k h : ℕ} {X : ℝ}

def total (y : K) (n : ℕ) : K := ∑ γ : (minpoly ℚ y).rootSet K, γ.val^n

theorem signed (y : K) (hy : IsIntegral ℤ y) (n : ℕ) :
    ∃ z : ℤ, (z : K) = total y n := by
  let p := minpoly ℚ y
  have hp : Irreducible p := minpoly.irreducible (Algebra.IsIntegral.isIntegral _)
  let : Fact ((p.map (algebraMap ℚ K)).Splits) := ⟨Normal.splits inferInstance _⟩
  apply Rank.fixed_integer
  · exact IsIntegral.sum _ fun i _ => (Rank.integral_roots hp
      (β := Edge.principal y) hy i).pow _
  intro σ
  unfold total
  rw [map_sum]
  simp only [map_pow]
  simpa only [Gal.galActionHom_restrict] using Equiv.sum_comp
    (Gal.galActionHom p K (Gal.restrict p K σ)) (fun i : p.rootSet K => i.val^n)

theorem error {y : K} (hy : Edge.Small s y) (n : ℕ) :
    ‖s (total y n) - s y ^ n‖ ≤ (minpoly ℚ y).natDegree := by
  let b := Edge.principal y
  let I := (univ : Finset ((minpoly ℚ y).rootSet K)).erase b
  unfold total
  rw [map_sum,← Finset.add_sum_erase _ _ (mem_univ b)]
  change ‖s (y^n) + ∑ γ ∈ I, s (γ.val^n) - s y ^ n‖ ≤ _
  rw [map_pow,add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 ?_).trans ?_)
  · intro i hi
    rw [map_pow,norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (Edge.root_bound hy i (mem_erase.mp hi).1)
  · simp only [nsmul_eq_mul,mul_one]
    have h := I.card_le_univ
    rw [Edge.card_roots] at h
    exact_mod_cast h

theorem unit_product {y : K} (hn : y ≠ 0) (hi : IsIntegral ℤ y)
    (hu : IsIntegral ℤ y⁻¹) {n : ℕ} (he : Even n) :
    (∏ i : (minpoly ℚ y).rootSet K, i.val^n) = 1 := by
  let p := minpoly ℚ y
  have hp : Irreducible p := minpoly.irreducible (Algebra.IsIntegral.isIntegral _)
  let : Fact ((p.map (algebraMap ℚ K)).Splits) := ⟨Normal.splits inferInstance _⟩
  have h := (Rank.product_unit_iff hp (β := Edge.principal y) hn hi).mpr hu
  obtain ⟨l,rfl⟩ := he
  rw [prod_pow,← two_mul,pow_mul]
  exact (congrArg (· ^ l) h).trans (one_pow _)

theorem estimate (he : s x = X) (hm : Exceptional s x h)
    {z : ℕ → Fin k → ℤ} (hz : BoundedRounding (consecutive X k) z) :
    ∃ C : ℝ, ∀ n : ℕ, ∀ i : Fin k, ∃ t : ℤ,
      (t : K) = ∑ γ : (minpoly ℚ (x^h)).rootSet K, (γ.val^n)^(2*(i.val+1)) ∧
      |(z (2*h*n) i:ℝ) - t| ≤ C := by
  obtain ⟨B,hB⟩ := hz
  refine ⟨B + (minpoly ℚ (x^h)).natDegree,fun n i => ?_⟩
  let a := n * (2 * (i.val+1))
  obtain ⟨t,ht⟩ := signed (x^h) hm.2.1 a
  refine ⟨t,ht.trans (by simp only [a,total,pow_mul]),?_⟩
  have hb := error (s := s) (y := x^h) hm.2.2 a
  rw [← ht,map_intCast,map_pow,he,← Complex.ofReal_pow,← Complex.ofReal_pow,
    ← Complex.ofReal_intCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hb
  have e : (X^h)^a = (consecutive X k i)^(2*h*n) := by
    unfold consecutive a
    rw [← pow_mul,← pow_mul]
    congr 1
    ring
  rw [e,abs_sub_comm] at hb
  exact (abs_sub_le _ _ _).trans (add_le_add (hB _ _) hb)

end RPH.Boundary

