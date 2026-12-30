module

public import RPH.SparseHomogeneous
public import RPH.SparseTransfer
public import RPH.SparsePower

@[expose] public section


/-! The product-one slice, embedded homogeneously by raising each variable
to the number of variables and dividing by the product. -/
noncomputable section
open scoped Classical
namespace RPH.Sparse.Slice
open FreeClosure
variable {s d : ℕ}

def z (s : ℕ) : (A (s+1))ˣ := ∏ i, Y i

def normalized (s : ℕ) (i : Fin (s+1)) : (A (s+1))ˣ := Y i ^ (s+1) / z s

def point (s : ℕ) : Fin (s+1) → (A s)ˣ := Fin.cases (∏ i, Y i)⁻¹ Y

def up (s : ℕ) : A s →ₐ[ℂ] A (s+1) := atUnits (fun i : Fin s => normalized s i.succ)

def down (s : ℕ) : A (s+1) →ₐ[ℂ] A s := atUnits (point s)

theorem normalized_prod (s : ℕ) : ∏ i, normalized s i = 1 := by
  simp only [normalized,Finset.prod_div_distrib,Finset.prod_pow,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,z,div_self']

theorem point_prod (s : ℕ) : ∏ i, point s i = 1 := by
  rw [Fin.prod_univ_succ]
  simp [point]

theorem up_point (i : Fin (s+1)) : push (up s) (point s i) = normalized s i := by
  refine Fin.cases ?_ (fun k => ?_) i
  · rw [point,Fin.cases_zero,map_inv,map_prod]
    simp only [up,atUnits_Y]
    have h := normalized_prod s
    rw [Fin.prod_univ_succ] at h
    exact (eq_inv_of_mul_eq_one_left h).symm
  · simp [point,up]

theorem down_z (s : ℕ) : push (down s) (z s) = 1 := by
  rw [z,map_prod]
  simp only [down,atUnits_Y,point_prod]

theorem down_up (s : ℕ) :
    (down s).comp (up s) = atUnits (fun i : Fin s => Y i ^ (s+1)) := by
  apply units_ext
  intro i
  rw [push_comp,up,atUnits_Y,atUnits_Y,normalized,map_div,map_pow,down_z,div_one]
  simp [down,point]

def extE (s : ℕ) (E : Fin d → ℕ) (j : Option (Fin d)) :=
  j.elim 0 (fun k => (s+1) * E k)

def extA (b : Fin d → Fin s → ℂ) (c : Fin d → ℂ) (j : Option (Fin d)) :
    Fin (s+1) → ℂ := j.elim (fun _ => 1) (fun k => Fin.cases (c k) (b k))

theorem extE_inj (s : ℕ) (E : Fin d → ℕ) (he : ∀ j, 0 < E j) (hi : Function.Injective E) :
    Function.Injective (extE s E) := by
  rintro (_|j) (_|k) h
  · rfl
  · exact False.elim ((Nat.mul_pos (Nat.succ_pos s) (he k)).ne' h.symm)
  · exact False.elim ((Nat.mul_pos (Nat.succ_pos s) (he j)).ne' h)
  · exact congrArg some (hi (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos s) h))

theorem extA_ne (b : Fin d → Fin s → ℂ) (hb : ∀ j i, b j i ≠ 0)
    (c : Fin d → ℂ) (hc : ∀ j, c j ≠ 0) (j : Option (Fin d)) (i : Fin (s+1)) : extA b c j i ≠ 0 := by
  cases j with
  | none => exact one_ne_zero
  | some j => exact Fin.cases (hc j) (hb j) i

def sums (E : Fin d → ℕ) (b : Fin d → Fin s → ℂ) (c : Fin d → ℂ) (j : Fin d) : A s :=
  ∑ i, algebraMap ℂ (A s) (extA b c (some j) i) * ↑(point s i ^ E j)

def full (E : Fin d → ℕ) (b : Fin d → Fin s → ℂ) (c : Fin d → ℂ) :=
  drows (extE s E) (extA b c) 0

theorem none_eq (E : Fin d → ℕ) (b : Fin d → Fin s → ℂ) (c : Fin d → ℂ) :
    full E b c none = ↑(z s) := by
  rw [full,drows,ite_eq_left (show extE s E none = 0 from rfl),dprod,zpow_one]
  rfl

theorem point_power (i : Fin (s+1)) (m : ℕ) :
    (↑(Y i ^ ((s+1)*m)) : A (s+1)) = (z s : A (s+1))^m * up s ↑(point s i ^ m) := by
  rw [← push_val,map_pow,up_point,← Units.val_pow_eq_pow_val,← Units.val_mul,← mul_pow,normalized,
    mul_div_cancel,pow_mul]

theorem some_eq (E : Fin d → ℕ) (he : ∀ j, 0 < E j)
    (b : Fin d → Fin s → ℂ) (c : Fin d → ℂ) (j : Fin d) :
    full E b c (some j) = full E b c none ^ E j * up s (sums E b c j) := by
  have hj : extE s E (some j) ≠ 0 := (Nat.mul_pos (Nat.succ_pos s) (he j)).ne'
  rw [none_eq,full,drows,ite_eq_right hj,sums,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show extE s E (some j) = (s+1)*E j from rfl,point_power,map_mul,AlgHom.commutes,
    Pi.zero_apply,Pi.zero_apply,map_zero,zero_mul,add_zero,mul_left_comm]

theorem slice (E : Fin d → ℕ) (he : ∀ j, 0 < E j) (hi : Function.Injective E)
    (hd : d < s) (b : Fin d → Fin s → ℂ) (hb : ∀ j i, b j i ≠ 0)
    (c : Fin d → ℂ) (hc : ∀ j, c j ≠ 0) :
    AlgebraicIndependent ℂ (sums E b c) ∧ ∀ h : A s, Over (sums E b c) h →
      ∃ p : MvPolynomial (Fin d) ℂ, MvPolynomial.aeval (sums E b c) p = h := by
  obtain ⟨hg,ht⟩ := drows_result (extE s E) (extE_inj s E he hi)
    (by simpa using hd) (extA b c) 0 (extA_ne b hb c hc)
  apply slice_descent _ E (up s) (down s) _ (full E b c) hg _ _ (some_eq E he b c)
  · intro U hu hz
    apply ht _ hu
    intro _ _
    apply hz
    rw [none_eq,dprod,zpow_neg_one]
    exact Units.mul_inv (z s)
  · rw [down_up]
    exact power_injective (s+1) (Nat.succ_pos s)
  · rw [none_eq]
    exact (z s).ne_zero
  · rw [none_eq]
    exact congrArg Units.val (down_z s)

end RPH.Sparse.Slice
