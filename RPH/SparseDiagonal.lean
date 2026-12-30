module

public import RPH.SparsePrimitive
public import RPH.SparseTorus

@[expose] public section


/-! The constants after the positive rows have been removed. -/
noncomputable section
open scoped Classical
open RPH.Laurent AddMonoidAlgebra Finset
namespace RPH.Sparse

variable {s : ℕ} {I : Type}

theorem diag_zero (s : ℕ) : diag s 0 = 1 := rfl

theorem diag_add (s : ℕ) (m n : ℤ) : diag s (m+n) = diag s m * diag s n := by
  unfold diag
  rw [single_mul_single,one_mul]
  rfl

theorem diag_mem (T : Subalgebra ℂ (R s)) (hp : diag s 1 ∈ T) (hm : diag s (-1) ∈ T)
    (k : ℤ) : diag s k ∈ T := by
  have h (m : ℤ) (hm : diag s m ∈ T) (n : ℕ) : diag s (n*m) ∈ T := by
    induction n with
    | zero => simpa only [Nat.cast_zero,zero_mul,diag_zero] using T.one_mem
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,diag_add]
      exact T.mul_mem ih hm
  by_cases hk : 0 ≤ k
  · simpa only [mul_one,Int.toNat_of_nonneg hk] using h _ hp k.toNat
  · simpa only [Int.toNat_of_nonneg (show 0 ≤ -k by omega),mul_neg_one,neg_neg]
      using h _ hm (-k).toNat

theorem equal_coords (h : R s) {i j : Fin s} (he : euler i h = euler j h)
    (x : Exponent s 0) (hx : x ∈ h.coeff.support) : atIdx i x = atIdx j x := by
  have e := congrArg (fun g : R s => g.coeff x) he
  have e' : (atIdx i x : ℂ) = atIdx j x := mul_right_cancel₀ (Finsupp.mem_support_iff.mp hx) e
  exact_mod_cast e'

theorem diagonal_mem (T : Subalgebra ℂ (R s)) (hp : diag s 1 ∈ T) (hm : diag s (-1) ∈ T)
    (a : Fin s) (h : R s) (he : ∀ i, euler i h = euler a h) : h ∈ T := by
  rw [← sum_coeff_single h,Finsupp.sum]
  apply T.sum_mem
  intro x hx
  have hd : single x (h.coeff x) = algebraMap ℂ (R s) (h.coeff x) * diag s (atIdx a x) := by
    change _ = single 0 (h.coeff x) * single _ (1 : ℂ)
    rw [single_mul_single,zero_add,mul_one]
    exact congrArg (fun u => single u (h.coeff x)) (exp_ext (fun i => equal_coords h (he i) x hx))
  rw [hd]
  exact T.mul_mem (T.algebraMap_mem _) (diag_mem T hp hm _)

theorem constant_mem (T : Subalgebra ℂ (R s))
    (h : R s) (he : ∀ i, euler i h = 0) : h ∈ T := by
  rw [← sum_coeff_single h,Finsupp.sum]
  apply T.sum_mem
  intro x hx
  have hx0 : x = 0 := by
    apply exp_ext
    intro i
    have e := congrArg (fun g : R s => g.coeff x) (he i)
    change (atIdx i x : ℂ) * h.coeff x = 0 at e
    have e' := (mul_eq_zero.mp e).resolve_right (Finsupp.mem_support_iff.mp hx)
    change atIdx i x = 0
    exact_mod_cast e'
  rw [hx0]
  exact T.algebraMap_mem _

variable [Fintype I]

theorem base_cut (a : Fin s) (E : I → ℕ) (J : I → Fin s → R s)
    (hj : ∀ j, E j = 0 → ∀ i, J j i = 1)
    (T : Subalgebra ℂ (R s))
    (hp : ∀ j, E j = 0 → diag s 1 ∈ T) (hm : ∀ j, E j = 0 → diag s (-1) ∈ T)
    (h : R s) (hc : Cut J E 0 h) : h ∈ T := by
  obtain ⟨q,hq,he⟩ := hc
  by_cases hz : ∃ j, E j = 0
  · obtain ⟨j,hj'⟩ := hz
    apply diagonal_mem T (hp j hj') (hm j hj') a h
    intro i
    rw [hq i,hq a]
    apply sum_congr rfl
    intro k _
    by_cases hk : E k = 0
    · rw [hj k hk,hj k hk]
    · rw [he k (Nat.pos_of_ne_zero hk),zero_mul,zero_mul]
  · apply constant_mem
    intro i
    rw [hq i]
    apply sum_eq_zero
    intro k _
    rw [he k (Nat.pos_of_ne_zero (fun h => hz ⟨k,h⟩)),zero_mul]

end RPH.Sparse
