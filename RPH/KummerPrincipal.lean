module

public import RPH.KummerAtlas

@[expose] public section


/-! A fully finite set of prime divisors and residue vectors for the
chosen normalized charts, including the rank-deficient case. -/
noncomputable section
open Multiplicative
open scoped Classical
namespace RPH.Kummer
variable {I L : Type} [Field L] (C : Type) [Field C] [IsAlgClosed C]
  [Algebra C L]

theorem order_of_constant (D : Lˣ →* Multiplicative (I → ℤ)) (x : Lˣ)
    (h : ∃ c : C, algebraMap C L c = x) : D x = 1 := by
  apply Multiplicative.toAdd.injective
  funext p
  let n := ((D x).toAdd p).natAbs + 1
  obtain ⟨y,hy⟩ := power_of_constant C x (Nat.succ_pos _) h (n := n)
  have hd : (n : ℤ) ∣ (D x).toAdd p := by
    refine ⟨(D y).toAdd p,?_⟩
    rw [hy,map_pow,toAdd_pow,Pi.smul_apply,nsmul_eq_mul]
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by rw [Int.natAbs_natCast]; exact Nat.lt_succ_self _)

variable [CharZero C] [CharZero L] [Algebra.EssFiniteType C L] {s : ℕ}

theorem principal_tests (t : Lattice s →* Lˣ) :
    ∃ (B : Set L) (D : Lˣ →* Multiplicative (AtlasRow C (Subtype.val : B → L) → ℤ)),
      IsTranscendenceBasis C (Subtype.val : B → L) ∧ Finite B ∧
      (∀ (p : AtlasRow C (Subtype.val : B → L)) (x : Lˣ),
        0 ≤ (D x).toAdd p ↔ DivisorOrder.LocalFraction p.2.val (x : L)) ∧
      (∀ x : Lˣ, D x = 1 ↔ ∃ c : C, algebraMap C L c = x) ∧
      (∀ x : Lˣ, {p | (D x).toAdd p ≠ 0}.Finite) ∧
      {p | ∃ j, matrix t D p j ≠ 0}.Finite ∧
      ((∃ u : Fin s → ℤ, u ≠ 0 ∧ (∀ n : ℕ, 1 < n → ¬ ∃ v, u = n • v) ∧
        (∃ c : C, algebraMap C L c = t (ofAdd u)) ∧ ∀ n : ℕ, 1 < n → ¬ maximal t n) ∨
      (∃ f : Fin s → _, ((matrix t D).submatrix f id).det ≠ 0 ∧
        ((∀ n : ℕ, 0 < n → maximal t n) ↔
          ∀ p ∈ ((matrix t D).submatrix f id).det.natAbs.primeFactors, test t D p))) := by
  obtain ⟨B,hb⟩ := exists_isTranscendenceBasis C L
  have hfin := finite_of_isTranscendenceBasis hb
  obtain ⟨D,hf,hr,hv⟩ := atlas_exists C hb
  have hd : constantKernel D C := fun x hx => model_intersection C _ (hr x hx)
  refine ⟨B,D,hb,hfin,hv,fun x => ⟨hd x,order_of_constant C D x⟩,hf,?_,
    alternatives t D C hd⟩
  simp only [Set.ofPred_exists]
  exact Set.finite_iUnion (fun j => hf (t (ofAdd (Pi.single j 1))))

end RPH.Kummer

