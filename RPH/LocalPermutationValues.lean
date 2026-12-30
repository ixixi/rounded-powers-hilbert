module

public import RPH.LocalPermutationRoots
public import RPH.RationalCoverGroup

@[expose] public section


/-! Branch tests for the three coefficient pencils and the shifted copies. -/
noncomputable section
open Polynomial RPH.RationalCover
open scoped Classical
namespace RPH.LocalPermutation

variable {p q f : ℂ[X]} {a b c t u : ℂ} {d : ℕ}

structure Mark (p q : ℂ[X]) (d : ℕ) (t : ℂ) : Prop where
  degree : (p - C t * q).natDegree = d
  den : ∀ x, (p - C t * q).eval x = 0 → q.eval x ≠ 0

def Branch (p q : ℂ[X]) (d : ℕ) (t : ℂ) : Prop :=
  Mark p q d t ∧ ∃ a, Double (p - C t * q) a

def Unbranched (p q : ℂ[X]) (d : ℕ) (t : ℂ) : Prop :=
  Mark p q d t ∧ (p - C t * q).Separable

theorem sep_deriv (h : f.Separable) (he : f.eval a = 0) : f.derivative.eval a ≠ 0 := by
  rw [Separable,isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ] at h
  exact (h a).resolve_left (not_not.mpr he)

theorem sep_of_deriv (h : ∀ a, f.eval a = 0 → f.derivative.eval a ≠ 0) : f.Separable := by
  rw [Separable,isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
  exact fun a => or_iff_not_imp_left.mpr fun e => h a (not_ne_iff.mp e)

theorem polynomial_mark (hf : f.natDegree = d) : Mark f 1 d t :=
  ⟨by rw [mul_one,natDegree_sub_C,hf],by simp⟩

theorem poly_branch (hf : f.natDegree = d) (h : Critical.Simple f.derivative f)
    (ht : t ∈ critical f) : Branch f 1 d t := by
  change t ∈ (↑(critical f) : Set ℂ) at ht
  rw [critical_eq h] at ht
  obtain ⟨a,ha,rfl⟩ := ht
  change f.derivative.eval a = 0 at ha
  refine ⟨polynomial_mark hf,a,?_⟩
  rw [mul_one]
  refine ⟨by simp,by simpa using ha,by simpa using sep_deriv h.1 ha,?_⟩
  intro z hz hd
  simp only [eval_sub,eval_C,sub_eq_zero] at hz
  simp only [map_sub,derivative_C,sub_zero] at hd
  exact h.2 hd ha hz

theorem poly_other (hf : f.natDegree = d) (ht : ∀ x, f.derivative.eval x = 0 → f.eval x ≠ t) :
    Unbranched f 1 d t := by
  refine ⟨polynomial_mark hf,sep_of_deriv ?_⟩
  intro z hz hd
  simp only [mul_one,eval_sub,eval_C,sub_eq_zero] at hz
  simp only [mul_one,map_sub,derivative_C,sub_zero] at hd
  exact ht z hd hz

theorem product_branch (hd : 2 ≤ d) (h0 : f.eval 0 ≠ 0)
    (h : Critical.Product d f) (ht : t ∈ prodPoints f) : Branch (-f) X d t := by
  have den (x : ℂ) (hx : (-f - C t * X).eval x = 0) : (X : ℂ[X]).eval x ≠ 0 := by
    rw [eval_X]
    rintro rfl
    simp [h0] at hx
  refine ⟨⟨?_,den⟩,?_⟩
  · rw [natDegree_sub_eq_left_of_natDegree_lt,natDegree_neg,h.2.1]
    rw [natDegree_neg,h.2.1]
    exact (natDegree_C_mul_le _ _).trans_lt (by rw [natDegree_X]; omega)
  · change t ∈ (↑(prodPoints f) : Set ℂ) at ht
    rw [prodPoints,imageRoots_eq _ _ h.2.2.2.2.1.ne_zero] at ht
    obtain ⟨a,ha,ht⟩ := ht
    change (Critical.numer f).eval a = 0 at ha
    have he := (h.2.2.2.2.2.1 a ha).2.symm.trans ht
    have hn : (X : ℂ[X]).eval a ≠ 0 := by rw [eval_X]; exact (h.2.2.2.2.2.1 a ha).1
    refine ⟨a,(eval_zero_iff hn).mpr (by rwa [eval_neg,eval_X]),?_,?_,?_⟩
    · simpa only [map_sub,map_neg,derivative_C_mul,derivative_X,mul_one,
        eval_sub,eval_neg,eval_C,sub_eq_zero] using he
    · have hi := sep_deriv h.2.2.2.2.1 ha
      simp only [Critical.numer,map_sub,derivative_mul,derivative_X,one_mul,
        add_sub_cancel_left,eval_mul,eval_X] at hi
      simpa only [map_sub,map_neg,derivative_C_mul,derivative_X,mul_one,derivative_C,sub_zero,
        eval_neg,ne_eq,neg_eq_zero] using (mul_ne_zero_iff.mp hi).2
    · intro z hz hdz
      have hh : -f.eval z / z = t := by
        simpa only [eval_neg,eval_X] using (eval_zero_iff (den z hz)).mp hz
      have hh' : (Critical.numer f).eval z = 0 := by
        simp only [map_sub,map_neg,derivative_C_mul,derivative_X,mul_one,
          eval_sub,eval_neg,eval_C,sub_eq_zero] at hdz
        rw [Critical.numer,eval_sub,eval_mul,eval_X]
        rw [eval_sub,eval_neg,eval_mul,eval_C,eval_X,← hdz] at hz
        linear_combination hz
      exact h.2.2.2.2.2.2.1 hh' ha (hh.trans ht.symm)

theorem shifted_mark (hf : f.natDegree = d) (hc : c ≠ 0) :
    Mark (shifted f b u) (C c) d t :=
  ⟨by rw [shifted_equation,natDegree_neg,natDegree_add_C,hf],by simp [hc]⟩

theorem shifted_branch (hf : f.natDegree = d) (hc : c ≠ 0)
    (h : Critical.Simple f.derivative f) (ht : t ∈ Critical.branches f c b u) :
    Branch (shifted f b u) (C c) d t := by
  obtain ⟨a,ha,hd⟩ := (Critical.branch_fiber hc b u t).mp ht
  refine ⟨shifted_mark hf hc, a,?_⟩
  rw [shifted_equation]
  simp only [map_add,derivative_C,add_zero] at hd
  refine ⟨by rw [eval_neg,ha,neg_zero],by simpa using hd,by simpa using sep_deriv h.1 hd,?_⟩
  intro z hz he
  simp only [map_neg, map_add,derivative_C,add_zero,eval_neg,neg_eq_zero] at he
  simp only [eval_neg,neg_eq_zero,eval_add,eval_C] at hz ha
  exact h.2 he hd (add_right_cancel (hz.trans ha.symm))

theorem shifted_other (hf : f.natDegree = d) (hc : c ≠ 0)
    (ht : t ∉ Critical.branches f c b u) :
    Unbranched (shifted f b u) (C c) d t := by
  refine ⟨shifted_mark hf hc,sep_of_deriv ?_⟩
  intro z hz hd
  rw [shifted_equation,eval_neg,neg_eq_zero] at hz
  rw [shifted_equation,map_neg,eval_neg,neg_eq_zero] at hd
  exact ht ((Critical.branch_fiber hc b u t).mpr ⟨z,hz,hd⟩)

end RPH.LocalPermutation
