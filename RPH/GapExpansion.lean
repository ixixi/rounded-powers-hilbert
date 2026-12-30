module

public import RPH.GapDefs

@[expose] public section


/-! Expansion of the trace gap using ordered pairs of distinct roots. -/
noncomputable section
open RPH.Laurent AddMonoidAlgebra Finset
open scoped Classical
namespace RPH.SimplePrime.Gap

variable {K : Type} [Field K] [NumberField K] {s : ℕ}

theorem off_diagonal {R I : Type} [CommRing R] [Fintype I] [DecidableEq I] (z : I → R) (b d : R) :
    (∑ i, z i ^ 2) + d - ((∑ i, z i) + b) ^ 2 =
      (d - b^2) - (∑ i, (2*b) * z i) - ∑ i, ∑ j ∈ univ.erase i, z i * z j := by
  have h : (∑ i, z i) ^ 2 = (∑ i, z i ^ 2) + ∑ i, ∑ j ∈ univ.erase i, z i * z j := by
    rw [pow_two,sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [mul_sum,← add_sum_erase _ (fun j => z i * z j) (mem_univ i),pow_two]
  rw [← mul_sum,add_sq,h]
  ring

variable (x : K) (w : Roots x → Fin s → ℤ) (c : ℕ) (b₁ b₂ : ℤ)

theorem expand :
    H x w c b₁ b₂ =
    single 0 ((b₂ : K) - (b₁ : K)^2) -
    (∑ i, single (exponent (w i) 0) ((2 * (b₁ : K)) * i.val ^ c)) -
    ∑ i, ∑ j ∈ univ.erase i, single (exponent (w i + w j) 0) (i.val^c * j.val^c) := by
  rw [H,off_diagonal]
  have h₀ : single (0 : Exponent s 0) ((b₂ : K) - (b₁ : K)^2) =
      (b₂ : RingOf K s 0) - (b₁ : RingOf K s 0)^2 := by
    change algebraMap K (RingOf K s 0) ((b₂ : K) - (b₁ : K)^2) = _
    rw [map_sub,map_intCast,map_pow,map_intCast]
  have h₁ : (2 : RingOf K s 0) * (b₁ : RingOf K s 0) = single 0 ((2 : K) * (b₁ : K)) := by
    change _ = algebraMap K (RingOf K s 0) ((2 : K) * (b₁ : K))
    rw [map_mul,map_ofNat,map_intCast]
  rw [h₀,h₁]
  have h₂ (u v : Fin s → ℤ) :
      (exponent u 0 : Exponent s 0) + exponent v 0 = exponent (u+v) 0 := by
    change exponent (u+v) (0 + 0 : Fin 0 → ℕ) = _
    rw [add_zero]
  simp only [monomial,single_mul_single,zero_add,h₂]

theorem coeff_H (u : Exponent s 0) :
    (H x w c b₁ b₂).coeff u =
    (if 0 = u then (b₂ : K) - (b₁ : K)^2 else 0) -
    (∑ i, if exponent (w i) 0 = u then (2 * (b₁ : K)) * i.val ^ c else 0) -
    ∑ i, ∑ j ∈ univ.erase i,
      if exponent (w i + w j) 0 = u then i.val^c * j.val^c else 0 := by
  simp only [expand,coeff_sub,coeff_sum,coeff_single,Finsupp.sub_apply,
    Finsupp.finsetSum_apply,Finsupp.single_apply]

theorem mem_cases {u : Exponent s 0} (hu : u ∈ (H x w c b₁ b₂).coeff.support) :
    (u = 0 ∧ b₂ ≠ b₁^2) ∨ (∃ i, u = exponent (w i) 0 ∧ b₁ ≠ 0) ∨
      ∃ i j, i ≠ j ∧ u = exponent (w i + w j) 0 := by
  rw [Finsupp.mem_support_iff,coeff_H] at hu
  by_contra! h
  apply hu
  have h₀ : (if 0 = u then (b₂ : K) - (b₁ : K)^2 else 0) = 0 := by
    split
    · rename_i h'
      rw [h.1 h'.symm,Int.cast_pow,sub_self]
    · rfl
  have h₁ (i : Roots x) (_ : i ∈ univ) :
      (if exponent (w i) 0 = u then (2 * (b₁ : K)) * i.val ^ c else 0) = 0 := by
    split
    · rename_i h'
      simp [h.2.1 i h'.symm]
    · rfl
  rw [h₀,sum_eq_zero h₁,sub_zero,zero_sub,neg_eq_zero]
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j hj
  exact ite_eq_right (h.2.2 i j (mem_erase.mp hj).1.symm).symm

end RPH.SimplePrime.Gap
