module

public import RPH.SparseMixedSystem

@[expose] public section


/-! Scalarizing a separated logarithmic derivative. -/
noncomputable section
open scoped Classical
open Polynomial Finset
namespace RPH.Sparse

variable {I K : Type} [Field K] {J d N : ℕ}

theorem scalar_laurent (D : Type) [Field D] [Algebra D K] {u : K} (hu : Transcendental D u)
    (a b : Fin J → D) (c : D)
    (hr : (∑ k, (algebraMap D K (a k) * u ^ (k.val+1) +
      algebraMap D K (b k) * u⁻¹ ^ (k.val+1))) = algebraMap D K c) :
    ∀ k, a k = 0 ∧ b k = 0 := by
  let p := ∑ k, (C (a k) * X ^ (J+(k.val+1)) + C (b k) * X ^ (J-(k.val+1)))
  have hu0 : u ≠ 0 := fun h => hu (h.symm ▸ isAlgebraic_zero)
  have hp : p = C c * X^J := by
    apply transcendental_iff_injective.mp hu
    rw [map_mul,aeval_C,map_pow,aeval_X,← hr,Finset.sum_mul]
    unfold p
    rw [map_sum]
    apply sum_congr rfl
    intro k _
    rw [map_add,map_mul,map_mul,aeval_C,aeval_C,map_pow,map_pow,aeval_X,pow_add,
      pow_sub₀ _ hu0 (by omega),inv_pow]
    ring
  intro i
  have h₁ := congrArg (fun g : Polynomial D => g.coeff (J+(i.val+1))) hp
  have h₂ := congrArg (fun g : Polynomial D => g.coeff (J-(i.val+1))) hp
  have x (k : Fin J) : J + (i.val+1) ≠ J-(k.val+1) := by omega
  have y (k : Fin J) : J - (i.val+1) ≠ J+(k.val+1) := by omega
  have z (k : Fin J) : J - (i.val+1) = J - (k.val+1) ↔ i = k := by omega
  have w (k : Fin J) : J + (i.val+1) = J + (k.val+1) ↔ i = k := by omega
  constructor
  · simpa only [p,finsetSum_coeff,coeff_add,coeff_C_mul_X_pow,w,
      ite_eq_right (x _),add_zero,sum_ite_eq,mem_univ,ite_true,
      ite_eq_right (show J+(i.val+1) ≠ J by omega)] using h₁
  · simpa only [p,finsetSum_coeff,coeff_add,coeff_C_mul_X_pow,z,
      ite_eq_right (y _),zero_add,sum_ite_eq,mem_univ,ite_true,
      ite_eq_right (show J-(i.val+1) ≠ J by omega)] using h₂

variable [Algebra ℂ K]

def lin (L : Fin d → K) (v : Fin d → ℂ) := ∑ j, L j * algebraMap ℂ K (v j)

theorem lin_mem (D : IntermediateField ℂ K) (L : Fin d → K) (hL : ∀ j, L j ∈ D)
    (v : Fin d → ℂ) : lin L v ∈ D :=
  D.sum_mem fun j _ => D.mul_mem (hL j) (D.algebraMap_mem _)

def plus (N : ℕ) (L : Fin d → K) (A : Fin J → I → Fin d → ℂ) (i : I) (k : Fin J) :=
  algebraMap ℂ K ((N*(k.val+1) : ℕ) : ℂ) * lin L (A k i)

theorem plus_mem (D : IntermediateField ℂ K) (L : Fin d → K) (hL : ∀ j, L j ∈ D)
    (A : Fin J → I → Fin d → ℂ) (i : I) (k : Fin J) :
    plus N L A i k ∈ D :=
  D.mul_mem (D.algebraMap_mem _) (lin_mem D L hL _)

theorem lin_jac (N : ℕ) (L : Fin d → K) (A B : Fin J → I → Fin d → ℂ)
    (Y : I → K) (i : I) :
    ∑ j, L j * evalJac N A B Y i j =
      ∑ k, (plus N L A i k * (Y i^N)^(k.val+1) + (-plus N L B i k) * (Y i^N)⁻¹^(k.val+1)) := by
  simp only [evalJac,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  simp only [plus,lin,mul_sum,sum_mul,neg_mul,← sum_neg_distrib,← sum_add_distrib,
    pow_mul,inv_pow,map_neg,map_mul]
  apply sum_congr rfl
  intro j _
  ring

theorem scalar_coordinates (D : IntermediateField ℂ K) (L : Fin d → K) (hL : ∀ j, L j ∈ D)
    (hn : 0 < N) (A B : Fin J → I → Fin d → ℂ)
    (Y : I → K) (μ : K) (hμ : IsAlgebraic D μ) (i : I)
    (hr : ∑ j, L j * evalJac N A B Y i j = μ)
    (hy : Transcendental D (Y i)) :
    ∀ k, lin L (A k i) = 0 ∧ lin L (B k i) = 0 := by
  let T := algebraicClosure D K
  have hm (A : Fin J → I → Fin d → ℂ) (k : Fin J) : plus N L A i k ∈ T :=
    mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap
      (⟨_,plus_mem (N := N) D L hL A i k⟩ : D))
  let a := fun k => (⟨_,hm A k⟩ : T)
  let b := fun k => (⟨_,T.neg_mem (hm B k)⟩ : T)
  let c := (⟨μ,mem_algebraicClosure_iff.mpr hμ⟩ : T)
  rw [lin_jac] at hr
  have h := scalar_laurent T ((hy.pow hn).extendScalars T) a b c hr
  intro k
  have hnz : algebraMap ℂ K ((N*(k.val+1) : ℕ) : ℂ) ≠ 0 := by
    apply (map_ne_zero_iff _ (algebraMap ℂ K).injective).mpr
    exact_mod_cast (Nat.mul_pos hn (Nat.succ_pos k.val)).ne'
  have h₁ : plus N L A i k = 0 := congrArg Subtype.val (h k).1
  have h₂ : -plus N L B i k = 0 := congrArg Subtype.val (h k).2
  exact ⟨(mul_eq_zero.mp h₁).resolve_left hnz,
    (mul_eq_zero.mp (neg_eq_zero.mp h₂)).resolve_left hnz⟩

theorem plus_polynomial (D : IntermediateField ℂ K) (L : Fin d → K) (hL : ∀ j, L j ∈ D)
    (N : ℕ) (A : Fin J → I → Fin d → ℂ) (Y : I → K) (i : I) :
    ∃ p : Polynomial D, aeval (Y i) p = ∑ j, L j * evalJac N A 0 Y i j := by
  let a := fun k => (⟨_,plus_mem (N := N) D L hL A i k⟩ : D)
  refine ⟨∑ k : Fin J, C (a k) * X^(N*(k.val+1)),?_⟩
  rw [map_sum,lin_jac]
  apply sum_congr rfl
  intro k _
  rw [map_mul,aeval_C,map_pow,aeval_X,pow_mul]
  have he : plus N L (0 : Fin J → I → Fin d → ℂ) i k = 0 := by simp [plus,lin]
  rw [he,neg_zero,zero_mul,add_zero]
  rfl

theorem mixed_annihilates (L : Fin d → K) (A B : Fin J → I → Fin d → ℂ) (i : I)
    (ha : ∀ k, lin L (A k i) = 0 ∧ lin L (B k i) = 0) : ∀ v ∈ mixedV A B i, lin L v = 0 := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k,rfl⟩ := hx
    cases k with
    | inl k => exact (ha k).1
    | inr k => exact (ha k).2
  | zero => simp [lin]
  | add x y _ _ hx hy =>
    simp only [lin,Pi.add_apply,map_add,mul_add,sum_add_distrib] at *
    rw [hx,hy,add_zero]
  | smul c x _ hx =>
    simp only [lin,Pi.smul_apply,smul_eq_mul,map_mul] at *
    simp_rw [mul_left_comm (L _) (algebraMap ℂ K c),← mul_sum,hx,mul_zero]

theorem mixed_fixed (A : Fin J → I → Fin d → ℂ) : mixedV A 0 = fixedV A := by
  funext i
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨k,rfl⟩
    cases k with
    | inl k => exact Submodule.subset_span ⟨k,rfl⟩
    | inr k => exact Submodule.zero_mem _
  · rintro _ ⟨k,rfl⟩
    exact Submodule.subset_span ⟨Sum.inl k,rfl⟩

end RPH.Sparse
