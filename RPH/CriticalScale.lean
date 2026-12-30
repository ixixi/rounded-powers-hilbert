module

public import RPH.CriticalSpecial

@[expose] public section


/-! A change of scale avoiding all prescribed nonzero critical-value differences. -/
noncomputable section
open Polynomial
open scoped Classical
namespace RPH.Critical
variable {K : Type} [Field K] [CharZero K] {d : ℕ} {t : K}

omit [CharZero K] in
theorem scale_critical (ht : t ≠ 0) (d : ℕ) (x : K) :
    (trin d (t^(d-1))).derivative.eval (t*x) = 0 ↔ (trin d (1:K)).derivative.eval x = 0 := by
  rw [trin_critical,trin_critical,mul_pow,mul_left_comm]
  exact mul_right_eq_self₀.trans (or_iff_left (pow_ne_zero _ ht))

omit [CharZero K] in
theorem scale_value (hd : 2 ≤ d) (t x : K) :
    (trin d (t^(d-1))).eval (t*x) = t^d * (trin d (1:K)).eval x := by
  simp only [trin,eval_sub,eval_pow,eval_X,eval_mul,eval_C,mul_pow,one_mul]
  rw [← mul_assoc (t^(d-1)),← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d),mul_sub]

def Avoid (F : K[X]) (s : K) : Prop :=
  ∀ x y, F.derivative.eval x = 0 → F.derivative.eval y = 0 → F.eval x - F.eval y ≠ s

theorem shift_witness (hd : 2 ≤ d) (S : Finset K) (hs : ∀ s ∈ S, s ≠ 0) :
    ∃ a : K, a ≠ 0 ∧ ∀ s ∈ S, Avoid (trin d a) s := by
  let F := trin d (1:K)
  let A := F.derivative.roots.toFinset
  let B := (S ×ˢ A ×ˢ A).image (fun p => p.1 / (F.eval p.2.1 - F.eval p.2.2))
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset (insert 0 (B.biUnion (fun b => nthRootsFinset d b)))
  rw [Finset.mem_insert,not_or] at ht
  refine ⟨t^(d-1),pow_ne_zero _ ht.1,fun s h x y hx hy he => ?_⟩
  obtain ⟨u,rfl⟩ : ∃ u, t*u = x := ⟨x/t,mul_div_cancel₀ _ ht.1⟩
  obtain ⟨v,rfl⟩ : ∃ v, t*v = y := ⟨y/t,mul_div_cancel₀ _ ht.1⟩
  have hm (z : K) (hz : (trin d (t^(d-1))).derivative.eval (t*z) = 0) : z ∈ A :=
    Multiset.mem_toFinset.mpr ((mem_roots (trin_simple hd one_ne_zero).ne_zero).mpr
      ((scale_critical ht.1 d z).mp hz))
  rw [scale_value hd,scale_value hd,← mul_sub] at he
  have hne : F.eval u - F.eval v ≠ 0 := right_ne_zero_of_mul (he.trans_ne (hs s h))
  apply ht.2
  refine Finset.mem_biUnion.mpr ⟨s / (F.eval u - F.eval v),?_,?_⟩
  · exact Finset.mem_image.mpr ⟨(s,u,v),
      Finset.mem_product.mpr ⟨h,Finset.mem_product.mpr ⟨hm _ hx,hm _ hy⟩⟩,rfl⟩
  · exact (mem_nthRootsFinset (by omega : 0 < d) _).mpr ((eq_div_iff hne).mpr he)

end RPH.Critical
