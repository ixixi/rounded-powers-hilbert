module

public import RPH.CoeffApply
public import RPH.Linear
public import RPH.FinitePrimeGroup
public import RPH.Ordering

@[expose] public section


/-! The generic trinomial has full group by a single specialization.
The two finite field certificates use the primes 3 and 2. -/
noncomputable section
open Polynomial Filter
namespace RPH.Digits
open RPH.FinitePrimeKernel RPH.FinitePrimePolynomial RPH.FinitePrimeTests
  RPH.FinitePrimeFactors RPH.FinitePrimeResidue

def sample : V := ⟨1,5,0,0,0⟩

theorem sample_group : Irreducible (poly ℚ sample) ∧ Groups.Full (poly ℚ sample) := by
  have wp : witness sample 3 5 = true := by decide
  have wq : witness sample 2 6 = true := by decide
  have hi := rational_irr ((five _ (by decide : 3 < 300)).mp wp)
  let K := (poly ℚ sample).SplittingField
  let : NumberField K := NumberField.of_module_finite ℚ K
  have hs := hi.separable
  have : IsGalois ℚ K := IsGalois.of_separable_splitting_field hs
  exact ⟨hi,FinitePrimeGroup.model (K := K) hs (SplittingField.splits _)
    (by decide : 3 < 300) (by decide : 2 < 300) wp wq⟩

def trinomial : Family 2 ℚ :=
  X^5 + C (MvPolynomial.X 0) * X + C (MvPolynomial.X 1)

theorem trinomial_degree : trinomial.natDegree = 5 := by
  unfold trinomial
  compute_degree!

theorem trinomial_group : Irreducible (generic trinomial) ∧ Groups.Full (generic trinomial) := by
  let z : Fin 2 → ℤ := ![5,1]
  have he : specialize trinomial z = poly ℚ sample := by
    simp [z,trinomial,specialize,poly,part,sample]
    ring
  have hi : Irreducible (specialize trinomial z) := he.symm ▸ sample_group.1
  have hd : (specialize trinomial z).natDegree = trinomial.natDegree := by
    rw [he,trinomial_degree,poly_degree]
  have hg := Linear.generic_of_specialization
    (MvPolynomial.eval (fun i => (z i : ℚ))) trinomial hd hi
  obtain ⟨e,h⟩ := Ordering.ordering_comparison 2 ℚ trinomial z
    (by rw [trinomial_degree]; decide) hg.separable hd hi.separable
  have hs : Groups.Full (specialize trinomial z) := he.symm ▸ sample_group.2
  refine ⟨hg,fun π => ?_⟩
  obtain ⟨τ,hτ⟩ := hs (e.permCongr π)
  have ht : rootAction (specialize trinomial z) τ = e.permCongr π :=
    Equiv.ext (fun x => Subtype.ext (hτ x).symm)
  have hm : π ∈ specialImage e := by
    refine ⟨τ,?_⟩
    dsimp only
    rw [ht]
    apply Equiv.ext
    intro x
    simp [Equiv.permCongr_apply]
  obtain ⟨σ,rfl⟩ := h hm
  exact ⟨σ,fun _ => rfl⟩

theorem eventual_trinomial {a : ℕ → Fin 2 → ℝ} (U : UniformAt a) :
    ∀ᶠ m in atTop,
      let P : ℚ[X] :=
        X^5 + C (⌊a m 0⌋ : ℚ) * X + C (⌊a m 1⌋ : ℚ)
      P.natDegree = 5 ∧ P.Separable ∧ Groups.Full P := by
  obtain ⟨η,hη,m₀,_,hh⟩ := U 1 (totalDegree trinomial+1) le_rfl (by omega)
  filter_upwards [eventually_ge_atTop m₀,
    eventual_linear_bound (polyHeight trinomial + logDisc ℚ) hη] with m hm hb
  have hp := hh m hm (floorSeqAt a m) ℚ trinomial
    ⟨by simp, by rw [trinomial_degree]; decide, natDegree_le_totalDegree _, by omega,
      trinomial_group.1.separable⟩ (by rwa [costAt,logErrorAt_floor,zero_add])
  have hs : (specialize trinomial (floorSeqAt a m)).natDegree = 5 ∧
      (specialize trinomial (floorSeqAt a m)).Separable ∧
      Groups.Full (specialize trinomial (floorSeqAt a m)) :=
    ⟨hp.1.trans trinomial_degree,hp.2.1,Groups.full_transport hp.2.2 trinomial_group.2⟩
  simpa [specialize,trinomial,floorSeqAt] using hs

def decimals : Fin 2 → ℝ := ![√2-1,√3-1]

theorem decimals_alg (i : Fin 2) : IsAlgebraic ℚ (decimals i) := by
  have hs (n : ℕ) : IsAlgebraic ℚ (√(n:ℝ) - 1) := by
    apply IsIntegral.isAlgebraic
    apply IsIntegral.sub _ isIntegral_one
    apply IsIntegral.of_pow (by decide : 0 < 2)
    rw [Real.sq_sqrt (by positivity)]
    exact isIntegral_natCast n
  fin_cases i
  · simpa [decimals] using hs 2
  · simpa [decimals] using hs 3

theorem radical_independence {a b c : ℚ}
    (he : (a:ℝ) + (b:ℝ) * √2 + (c:ℝ) * √3 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  by_cases hb : b = 0
  · rw [hb,Rat.cast_zero,zero_mul,add_zero] at he
    by_cases hc : c = 0
    · exact ⟨by simpa [hc] using he,hb,hc⟩
    exfalso
    apply (by rw [irrational_sqrt_ofNat_iff]; norm_num : Irrational (√3))
    refine ⟨-a/c,?_⟩
    rw [Rat.cast_div,Rat.cast_neg,div_eq_iff (by exact_mod_cast hc : (c:ℝ) ≠ 0)]
    linarith
  by_cases hc : c = 0
  · rw [hc,Rat.cast_zero,zero_mul,add_zero] at he
    exfalso
    apply (by rw [irrational_sqrt_ofNat_iff]; norm_num : Irrational (√2))
    refine ⟨-a/b,?_⟩
    rw [Rat.cast_div,Rat.cast_neg,div_eq_iff (by exact_mod_cast hb : (b:ℝ) ≠ 0)]
    linarith
  exfalso
  apply (by rw [irrational_sqrt_ofNat_iff]; norm_num : Irrational (√6))
  refine ⟨(a^2-2*b^2-3*c^2)/(2*b*c),?_⟩
  have hq := congrArg (fun x : ℝ => x^2)
    (show (b:ℝ)*√2+(c:ℝ)*√3 = -(a:ℝ) by linarith)
  have hn : (2:ℝ)*b*c ≠ 0 := by exact_mod_cast mul_ne_zero (mul_ne_zero (by norm_num) hb) hc
  push_cast
  rw [div_eq_iff hn, show (6:ℝ) = 2*3 by norm_num,Real.sqrt_mul (by norm_num)]
  nlinarith [congrArg (fun x : ℝ => (b:ℝ)^2*x) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)),
    congrArg (fun x : ℝ => (c:ℝ)^2*x) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))]

theorem decimals_independent :
    LinearIndependent ℚ (fun i : Option (Fin 2) => i.elim (1:ℝ) decimals) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg
  simp [Fintype.sum_option,Fin.sum_univ_two,decimals,Algebra.smul_def] at hg
  obtain ⟨ha,hb,hc⟩ := radical_independence
    (a := g none - g (some 0) - g (some 1)) (b := g (some 0)) (c := g (some 1))
    (by push_cast; linarith)
  rintro (_|i)
  · simpa [hb,hc] using ha
  · fin_cases i
    · exact hb
    · exact hc

theorem decimal_quintic (H : Coeff.conclusion (10:ℝ) (Coeff.linear decimals)) :
    ∀ᶠ m : ℕ in atTop,
      let P : ℚ[X] := X^5 + C (⌊(√2-1)*(10:ℝ)^m⌋ : ℚ) * X +
        C (⌊(√3-1)*(10:ℝ)^m⌋ : ℚ)
      P.natDegree = 5 ∧ P.Separable ∧ Groups.Full P := by
  obtain ⟨h₁,h₂,h₃⟩ := Coeff.leading_digits (by decide : 1 < 10) decimals
    (by simpa using H) _ (boundedRoundingAt_floor _)
  simpa [decimals] using eventual_trinomial (h₃.mp (h₂.mp (h₁.mp decimals_independent)))

end RPH.Digits
