module

public import RPH.SparseDiagonal
public import RPH.SparseJacobian

@[expose] public section


/-! Relative algebraic closure for separated powers, with an optional product row. -/
noncomputable section
open scoped Classical
open RPH.Laurent AddMonoidAlgebra Finset
namespace RPH.Sparse

variable {s : ℕ} {I : Type}

def pos (E : I → ℕ) (A : I → Fin s → ℂ) (j : I) (i : Fin s) : ℂ :=
  if E j = 0 then 1 else E j * A j i

def neg (E : I → ℕ) (B : I → Fin s → ℂ) (j : I) (i : Fin s) : ℂ :=
  -(E j : ℂ) * B j i

def mat (E : I → ℕ) (A B : I → Fin s → ℂ) := jac E (pos E A) (neg E B)

def factor (s : ℕ) (E : I → ℕ) (j : I) : R s :=
  if E j = 0 then diag s 1 else 1

theorem mat_zero (E : I → ℕ) (A B : I → Fin s → ℂ) (j : I) (hj : E j = 0)
    (i : Fin s) : mat E A B j i = 1 := by
  unfold mat jac pos neg mono
  rw [hj,ite_eq_left rfl,Nat.cast_zero,Nat.cast_zero,neg_zero,neg_zero,zero_mul,single_zero,add_zero]
  simp only [Pi.single_zero]
  rfl

theorem euler_axis (i : Fin s) (c : ℂ) (m : ℤ) :
    euler i (mono i m c) = mono i m ((m : ℂ) * c) := by
  unfold mono
  rw [euler_single]
  change single _ (((Pi.single i m : Fin s → ℤ) i : ℂ) * c) = _
  rw [Pi.single_eq_same]

theorem euler_away {i k : Fin s} (hik : i ≠ k) (c : ℂ) (m : ℤ) :
    euler i (mono k m c) = 0 := by
  unfold mono
  rw [euler_single]
  change single _ (((Pi.single k m : Fin s → ℤ) i : ℂ) * c) = _
  rw [Pi.single_eq_of_ne hik,Int.cast_zero,zero_mul,single_zero]

theorem euler_row (E : I → ℕ) (A B : I → Fin s → ℂ) (j : I) (hj : E j ≠ 0)
    (i : Fin s) : euler i (rows E A B j) = mat E A B j i := by
  rw [rows,ite_eq_right hj,map_sum,sum_eq_single_of_mem i (mem_univ i)]
  · unfold mat jac pos neg
    rw [map_add,euler_axis,euler_axis,ite_eq_right hj,Int.cast_neg,Int.cast_natCast]
  · intro k _ hk
    rw [jac,map_add,euler_away (Ne.symm hk),euler_away (Ne.symm hk),add_zero]

theorem closed (E : I → ℕ) (A B : I → Fin s → ℂ) : ClosedRows (mat E A B) := by
  intro j i k
  by_cases hj : E j = 0
  · rw [mat_zero E A B j hj,mat_zero E A B j hj]
    exact (show euler i 1 = 0 by simpa only [map_one] using euler_const i 1).trans
      (show euler k 1 = 0 by simpa only [map_one] using euler_const k 1).symm
  rw [← euler_row E A B j hj,← euler_row E A B j hj,euler_comm]

theorem scaled (E : I → ℕ) (A B : I → Fin s → ℂ) (j : I) :
    grad (rows E A B j) = factor s E j • mat E A B j := by
  funext i
  rw [Pi.smul_apply,smul_eq_mul,factor]
  by_cases hj : E j = 0
  · rw [ite_eq_left hj,mat_zero E A B j hj,mul_one,rows,ite_eq_left hj,grad,diag,euler_single]
    change single _ (((1 : ℤ) : ℂ) * 1) = _
    rw [Int.cast_one,one_mul]
  · rw [ite_eq_right hj,one_mul]
    exact euler_row E A B j hj i

theorem factor_ne (s : ℕ) (E : I → ℕ) (j : I) : factor s E j ≠ 0 := by
  unfold factor
  split
  · intro h
    have he := diag_add s 1 (-1)
    rw [h,zero_mul,add_neg_cancel,diag_zero] at he
    exact one_ne_zero he
  · exact one_ne_zero

theorem pos_ne (E : I → ℕ) (A : I → Fin s → ℂ) (ha : ∀ j i, A j i ≠ 0)
    (j : I) (i : Fin s) : pos E A j i ≠ 0 := by
  unfold pos
  split
  · exact one_ne_zero
  · exact mul_ne_zero (by exact_mod_cast ‹E j ≠ 0›) (ha j i)

variable [Fintype I]

theorem rows_result (E : I → ℕ) (hi : Function.Injective E) (hd : Fintype.card I < s)
    (A B : I → Fin s → ℂ) (ha : ∀ j i, A j i ≠ 0) :
    AlgebraicIndependent ℂ (rows E A B) ∧
    ∀ (T : Subalgebra ℂ (R s)), (∀ j, rows E A B j ∈ T) →
      (∀ j, E j = 0 → diag s (-1) ∈ T) →
      ∀ h : R s, IsAlgebraic (Algebra.adjoin ℂ (Set.range (rows E A B))) h → h ∈ T := by
  have hs : 0 < s := Nat.zero_lt_of_lt hd
  let a : Fin s := ⟨0,hs⟩
  have hp := pos_ne E A ha
  have ho : CanOmit (mat E A B) :=
    omit_column E hi hd _ _ hp (by intro j hj i; simp [neg,hj])
  refine ⟨independent ho hs _ _ (factor_ne s E) (scaled E A B),?_⟩
  intro T hT hm h hH
  have step (n : ℕ) : ∀ g : R s, Cut (mat E A B) E n g → g ∈ T := by
    induction n with
    | zero =>
      apply base_cut a E _ (mat_zero E A B) T _ hm
      intro j hj
      simpa only [rows,ite_eq_left hj] using hT j
    | succ n ih =>
      intro g hg
      by_cases ht : ∃ j, E j = n+1
      · obtain ⟨j,hj⟩ := ht
        have e := terms_of E _ _ hi hp ho (closed E A B) a j hj
          (euler_row E A B j (by omega)) hg
        exact e.mem T (hT j) ih
      obtain ⟨q,hq,he⟩ := hg
      apply ih
      refine ⟨q,hq,fun k hk => he k ?_⟩
      have : E k ≠ n+1 := fun h => ht ⟨k,h⟩
      omega
  obtain ⟨q,hq⟩ := gradient_system ho _ _ (scaled E A B) h hH
  apply step (univ.sup E)
  exact ⟨q,hq,fun k hk => False.elim ((not_lt_of_ge (le_sup (f := E) (mem_univ k))) hk)⟩

end RPH.Sparse
