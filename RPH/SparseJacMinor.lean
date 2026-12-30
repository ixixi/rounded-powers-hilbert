module

public import RPH.SparseMonomial
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section


/-! Every maximal minor of the separated logarithmic Jacobian has a
distinguished monomial. Only the identity permutation and the positive
terms contribute, including when there is a constant row. -/
noncomputable section
open scoped Classical
open RPH.Laurent AddMonoidAlgebra
namespace RPH.Sparse

variable {s : ℕ} {I : Type}

def axis (i : Fin s) (e : ℤ) : Exponent s 0 :=
  toLex (toLex (Pi.single i e), toLex 0)

def axisWeight (a : Fin s) : Exponent s 0 →+ ℤ where
  toFun := atIdx a
  map_zero' := rfl
  map_add' _ _ := rfl

theorem axis_sum (v : I ↪ Fin s) (u : Finset I) (e : I → ℤ) (i : I) :
    axisWeight (v i) (∑ k ∈ u, axis (v k) (e k)) = if i ∈ u then e i else 0 := by
  rw [map_sum]
  have h (k : I) : axisWeight (v i) (axis (v k) (e k)) = if k = i then e k else 0 := by
    change (Pi.single (v k) (e k) : Fin s → ℤ) (v i) = _
    simp [Pi.single_apply,eq_comm]
  simp_rw [h]
  simp

variable [Fintype I]

def diagExp (v : I ↪ Fin s) (E : I → ℕ) : Exponent s 0 :=
  ∑ i, axis (v i) (E i)

/-- Choosing even one negative term precludes the specified monomial,
unless that term has exponent zero, in which case its coefficient vanishes. -/
theorem negative_term (v : I ↪ Fin s) (E : I → ℕ) (A B : I → Fin s → ℂ)
    (hb : ∀ j, E j = 0 → ∀ i, B j i = 0) (σ : Equiv.Perm I)
    (u : Finset I) (hu : u ≠ Finset.univ) :
    ((∏ i ∈ u, mono (v i) (E (σ i)) (A (σ i) (v i))) *
      ∏ i ∈ Finset.univ \ u, mono (v i) (-(E (σ i) : ℤ)) (B (σ i) (v i))).coeff
        (diagExp v E) = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, i ∉ u := by
    by_contra! h
    exact hu (Finset.eq_univ_of_forall h)
  have hi' : i ∈ Finset.univ \ u := by simp [hi]
  by_cases h : E (σ i) = 0
  · rw [Finset.prod_eq_zero hi' (by simp [mono,hb _ h]),mul_zero]
    rfl
  have hn : (∑ k ∈ u, axis (v k) (E (σ k))) +
      (∑ k ∈ Finset.univ \ u, axis (v k) (-(E (σ k) : ℤ))) ≠ diagExp v E := by
    intro he
    have hw := congrArg (axisWeight (v i)) he
    rw [diagExp,map_add,axis_sum,axis_sum,axis_sum,ite_eq_right hi,ite_eq_left hi',
      ite_eq_left (Finset.mem_univ _)] at hw
    omega
  unfold mono
  rw [prod_single,prod_single,single_mul_single,coeff_single,Finsupp.single_apply]
  exact ite_eq_right hn

theorem perm_coeff (v : I ↪ Fin s) (E : I → ℕ) (hi : Function.Injective E)
    (A B : I → Fin s → ℂ) (hb : ∀ j, E j = 0 → ∀ i, B j i = 0) (σ : Equiv.Perm I) :
    (∏ i, jac E A B (σ i) (v i)).coeff (diagExp v E) =
      if σ = 1 then ∏ i, A i (v i) else 0 := by
  unfold jac
  rw [Finset.prod_add,coeff_sum,Finsupp.finsetSum_apply,
    Finset.sum_eq_single_of_mem Finset.univ (Finset.mem_powerset.mpr (Finset.Subset.refl _))]
  · rw [Finset.sdiff_self,Finset.prod_empty,mul_one]
    unfold mono
    rw [prod_single,coeff_single,Finsupp.single_apply]
    have he : (∑ i, axis (v i) (E (σ i))) = diagExp v E ↔ σ = 1 := by
      constructor
      · intro h
        ext i
        apply hi
        have hw := congrArg (axisWeight (v i)) h
        rw [diagExp,axis_sum,axis_sum,ite_eq_left (Finset.mem_univ _),
          ite_eq_left (Finset.mem_univ _)] at hw
        exact_mod_cast hw
      · rintro rfl
        rfl
    split
    · rename_i h
      have hs := he.mp h
      subst σ
      simp
    · rename_i h
      exact (ite_eq_right (mt he.mpr h)).symm
  · intro u _ hu
    exact negative_term v E A B hb σ u hu

/-- The columns are indexed by their distinct positions in the torus. -/
def jacMinor (v : I ↪ Fin s) (E : I → ℕ) (A B : I → Fin s → ℂ) :
    Matrix I I (R s) := Matrix.of fun j i => jac E A B j (v i)

theorem minor_coeff [DecidableEq I] (v : I ↪ Fin s) (E : I → ℕ) (hi : Function.Injective E)
    (A B : I → Fin s → ℂ) (hb : ∀ j, E j = 0 → ∀ i, B j i = 0) :
    (jacMinor v E A B).det.coeff (diagExp v E) = ∏ i, A i (v i) := by
  rw [Matrix.det_apply,coeff_sum,Finsupp.finsetSum_apply]
  simp only [jacMinor, Matrix.of_apply, Units.smul_def, coeff_smul_apply, perm_coeff v E hi A B hb]
  rw [Finset.sum_eq_single_of_mem (1 : Equiv.Perm I) (Finset.mem_univ _)]
  · simp
  · intro σ _ hσ
    simp [hσ]

theorem minor_ne_zero [DecidableEq I] (v : I ↪ Fin s) (E : I → ℕ) (hi : Function.Injective E)
    (A B : I → Fin s → ℂ) (ha : ∀ j i, A j i ≠ 0)
    (hb : ∀ j, E j = 0 → ∀ i, B j i = 0) :
    (jacMinor v E A B).det ≠ 0 := by
  intro h
  have hc := minor_coeff v E hi A B hb
  rw [h] at hc
  exact (Finset.prod_ne_zero_iff.mpr (fun i _ => ha i (v i))) hc.symm

end RPH.Sparse
