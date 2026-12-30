module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees

@[expose] public section


/-! Homogeneous base equations in integral frames. All affine opens
use the same index for the denominator of a given rational function. -/
noncomputable section
open MvPolynomial
open scoped Classical
namespace RPH.ModelHeight
variable {α K E Ω C : Type} [Fintype α] [Field K] [Field E] [Field Ω] [Algebra K E]
    [Algebra E Ω] [CommRing C] [Algebra C Ω]

structure BaseForm (K : Type) [Field K] {E : Type} [Field E] [Algebra K E] (x : α → E) where
  P : MvPolynomial α K
  N : ℕ
  bound : P.totalDegree ≤ N
  nz : aeval x P ≠ 0

namespace BaseForm
variable {x : α → E} (g : K →+* C) (u v : α → C)

def homogenize (P : MvPolynomial α K) (N : ℕ) : C :=
  ∑ d ∈ P.support, g (P.coeff d) * ∏ i, u i ^ d i * v i ^ (N - d i)

def localValue (b : BaseForm K x) : C := homogenize g u v b.P b.N

variable (hg : ∀ c, algebraMap C Ω (g c) = algebraMap E Ω (algebraMap K E c))
    (hu : ∀ i, algebraMap C Ω (u i) = algebraMap C Ω (v i) * algebraMap E Ω (x i))

include hg hu in
theorem evaluate (P : MvPolynomial α K) (N : ℕ) (hP : P.totalDegree ≤ N) :
    algebraMap C Ω (homogenize g u v P N) =
      algebraMap E Ω (aeval x P) * (∏ i, algebraMap C Ω (v i)) ^ N := by
  simp only [homogenize,aeval_def,eval₂_eq',map_sum,map_mul,map_prod,map_pow,hg,hu,
    Finset.sum_mul,← Finset.prod_pow]
  apply Finset.sum_congr rfl
  intro d hd
  rw [mul_assoc,← Finset.prod_mul_distrib]
  apply congrArg (_ * ·)
  apply Finset.prod_congr rfl
  intro i _
  have h : d i ≤ N := (le_degreeOf_of_mem_support i hd).trans
    ((degreeOf_le_totalDegree P i).trans hP)
  rw [mul_pow,mul_comm (_ ^ d i),mul_assoc,← pow_add,Nat.add_sub_of_le h]

include hg hu in
theorem localValue_nonzero (hv : ∀ i, algebraMap C Ω (v i) ≠ 0) (b : BaseForm K x) :
    algebraMap C Ω (localValue g u v b) ≠ 0 := by
  rw [localValue,evaluate g u v hg hu _ _ b.bound]
  exact mul_ne_zero ((map_ne_zero _).mpr b.nz)
    (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => hv i))

end BaseForm

omit [Fintype α] in
theorem homogeneous_fraction (K : Type) [Field K] [Algebra K E] (x : α → E)
    (hx : IntermediateField.adjoin K (Set.range x) = ⊤) (a : E) :
    ∃ (b : BaseForm K x) (P : MvPolynomial α K),
      P.totalDegree ≤ b.N ∧ aeval x b.P * a = aeval x P := by
  by_cases h : a = 0
  · exact ⟨⟨1,0,by simp,by simp⟩,0,by simp,by simp [h]⟩
  obtain ⟨P,Q,e⟩ := (IntermediateField.mem_adjoin_range_iff K x a).mp (by rw [hx]; trivial)
  have hn : aeval x Q ≠ 0 := by
    intro hz
    rw [hz,div_zero] at e
    exact h e
  exact ⟨⟨Q,max Q.totalDegree P.totalDegree,le_max_left _ _,hn⟩,P,le_max_right _ _,
    (mul_comm _ _).trans ((eq_div_iff hn).mp e)⟩

theorem denominators (x : α → E) (hx : IntermediateField.adjoin K (Set.range x) = ⊤)
    (g : K →+* C) (u v : α → C)
    (hg : ∀ c, algebraMap C Ω (g c) = algebraMap E Ω (algebraMap K E c))
    (hu : ∀ i, algebraMap C Ω (u i) = algebraMap C Ω (v i) * algebraMap E Ω (x i))
    (a : E) : ∃ (b : BaseForm K x) (n : C),
      algebraMap C Ω (BaseForm.localValue g u v b) * algebraMap E Ω a = algebraMap C Ω n := by
  obtain ⟨b,P,hP,he⟩ := homogeneous_fraction K x hx a
  refine ⟨b,BaseForm.homogenize g u v P b.N,?_⟩
  rw [BaseForm.localValue,BaseForm.evaluate g u v hg hu _ _ b.bound,
    BaseForm.evaluate g u v hg hu _ _ hP,mul_right_comm,← map_mul,he]

end RPH.ModelHeight
