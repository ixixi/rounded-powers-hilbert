module

public import RPH.FactorCompact
public import RPH.MonicFactor
public import Mathlib.RingTheory.Polynomial.GaussNorm

@[expose] public section


/-! Kronecker substitution preserves the exact local maximum norm at every
place. The real coefficient norm is the norm of a finite vector. -/
noncomputable section
open Polynomial Height NumberField
open scoped Classical
namespace RPH.Factor
variable {k D N : ℕ} {F : Family k ℚ} {f : ℚ[X]}

def maximum (v : AbsoluteValue ℚ ℝ) (F : Family k ℚ) := ⨆ i, v (coeffTuple F i)

theorem monic_one (hf : F.Monic) : ∃ i, coeffTuple F i = 1 := by
  have hn : F.natDegree ∈ F.support := mem_support_iff.mpr
    (by rw [hf.coeff_natDegree]; exact one_ne_zero)
  have h : (0 : Fin k →₀ ℕ) ∈ (F.coeff F.natDegree).support := by
    rw [hf.coeff_natDegree,MvPolynomial.support_one]
    exact Finset.mem_singleton_self _
  refine ⟨⟨⟨_,_⟩,Finset.mem_sigma.mpr ⟨hn,h⟩⟩,?_⟩
  change (F.coeff F.natDegree).coeff 0 = 1
  rw [hf.coeff_natDegree]; simp

theorem maximum_ge (hf : F.Monic) (v : AbsoluteValue ℚ ℝ) : 1 ≤ maximum v F := by
  obtain ⟨i,hi⟩ := monic_one hf
  exact Finite.le_ciSup_of_le i (by rw [hi,map_one])

theorem tuple_ne (hf : F.Monic) : coeffTuple F ≠ 0 := by
  obtain ⟨i,hi⟩ := monic_one hf
  intro e
  rw [e,Pi.zero_apply] at hi
  exact zero_ne_one hi

theorem maximum_gauss (hf : F.Monic) (hd : totalDegree F ≤ D)
    (v : AbsoluteValue ℚ ℝ) : maximum v F = gaussNorm v 1 (encode D k F) := by
  have : Nonempty (↥(coeffIndex F)) := ⟨(monic_one hf).choose⟩
  apply le_antisymm
  · apply ciSup_le
    intro i
    obtain ⟨j,hj⟩ := encoded_tuple hf hd i
    have h := le_gaussNorm v (encode D k F) (zero_le_one : (0:ℝ) ≤ 1) j.val
    rwa [hj,one_pow,mul_one] at h
  obtain ⟨i,hi⟩ := exists_eq_gaussNorm v 1 (encode D k F)
  rw [hi,one_pow,mul_one]
  by_cases he : (encode D k F).coeff i = 0
  · rw [he,map_zero]
    exact zero_le_one.trans (maximum_ge hf v)
  obtain ⟨m,hm,rfl⟩ := support_image (mem_support_iff.mpr he)
  rw [key_coeff hd hm,flat_coeff]
  have hc := MvPolynomial.mem_support_iff.mp hm
  rw [flat_coeff] at hc
  have hn : m 0 ∈ F.support := mem_support_iff.mpr fun h => hc (by rw [h];simp)
  let j : ↥(coeffIndex F) :=
    ⟨⟨m 0,m.tail⟩,Finset.mem_sigma.mpr ⟨hn,MvPolynomial.mem_support_iff.mpr hc⟩⟩
  exact Finite.le_ciSup_of_le j le_rfl

def realCoeffs (N : ℕ) (f : ℚ[X]) : VectorBox N :=
  toFn (N+1) (f.map (algebraMap ℚ ℝ))

theorem real_maximum (v : InfinitePlace ℚ) (hf : f.natDegree ≤ N) :
    gaussNorm v.val 1 f = ‖realCoeffs N f‖ := by
  have he (i : Fin (N+1)) : ‖realCoeffs N f i‖ = v.val (f.coeff i.val) := by
    change ‖(f.map (algebraMap ℚ ℝ)).coeff i.val‖ = v (f.coeff i.val)
    rw [coeff_map,Real.norm_eq_abs,Rat.infinitePlace_apply,Rat.cast_abs]
    rfl
  apply le_antisymm
  · obtain ⟨i,hi⟩ := exists_eq_gaussNorm v.val 1 f
    rw [hi,one_pow,mul_one]
    by_cases h : i < N+1
    · exact (he ⟨i,h⟩).symm.le.trans (norm_le_pi_norm _ _)
    rw [coeff_eq_zero_of_natDegree_lt (by omega),map_zero]
    exact norm_nonneg _
  apply (pi_norm_le_iff_of_nonneg (gaussNorm_nonneg v.val f (zero_le_one : (0:ℝ) ≤ 1))).mpr
  intro i
  rw [he]
  simpa only [one_pow,mul_one] using le_gaussNorm v.val f (zero_le_one : (0:ℝ) ≤ 1) i.val

theorem real_multiply {g : ℚ[X]} (hf : f.natDegree ≤ N) (hg : g.natDegree ≤ N) :
    convolution (realCoeffs N f) (realCoeffs N g) = realCoeffs (N+N) (f*g) := by
  have hp (a : ℚ[X]) (h : a.natDegree ≤ N) : (a.map (algebraMap ℚ ℝ)).natDegree < N+1 :=
    Nat.lt_succ_of_le (natDegree_map_le.trans h)
  rw [convolution,realCoeffs,realCoeffs,realCoeffs,Polynomial.map_mul,
    ofFn_comp_toFn_eq_id_of_natDegree_lt (hp _ hf),ofFn_comp_toFn_eq_id_of_natDegree_lt (hp _ hg)]

end RPH.Factor
