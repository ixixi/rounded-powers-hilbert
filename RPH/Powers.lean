module

public import RPH.Torus
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section


/-! The common-power argument and the maximal-minor test on a character
lattice. A divisor valuation never replaces a test at an exceptional prime. -/
noncomputable section
open Multiplicative
namespace RPH
variable {s : ℕ} {L : Type} [Field L]
abbrev Lattice (s : ℕ) := Multiplicative (Fin s → ℤ)

def KummerTest (t : Lattice s →* Lˣ) (n : ℕ) : Prop :=
  ∀ u : Fin s → ℤ, ∀ y : Lˣ, t (ofAdd u) = y^n → ∃ v : Fin s → ℤ, u = n • v

theorem power_of_unity (C : Type) [Field C] [IsAlgClosed C] [Algebra C L]
    {ζ : Lˣ} {p m : ℕ} (hp : 0 < p) (hm : 0 < m) (hz : ζ^p = 1) :
    ∃ r : Lˣ, r ^ m = ζ := by
  have h : (ζ : L)^p = 1 := by rw [← Units.val_pow_eq_pow_val,hz,Units.val_one]
  have halg : (ζ : L) ∈ algebraicClosure C L := by
    apply mem_algebraicClosure_iff.mpr
    exact isAlgebraic_iff_isIntegral.mpr (IsIntegral.of_pow hp (by rw [h]; exact isIntegral_one))
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure C L),IntermediateField.mem_bot] at halg
  obtain ⟨x,hx⟩ := halg
  obtain ⟨z,hz'⟩ := IsAlgClosed.exists_pow_nat_eq x hm
  have hr : (algebraMap C L z)^m = ζ := by rw [← map_pow,hz',hx]
  have hn : algebraMap C L z ≠ 0 := by
    intro he
    rw [he,zero_pow hm.ne'] at hr
    exact ζ.ne_zero hr.symm
  exact ⟨Units.mk0 _ hn,Units.ext (by rw [Units.val_pow_eq_pow_val];exact hr)⟩

theorem prime_to_all (C : Type) [Field C] [IsAlgClosed C] [Algebra C L]
    (t : Lattice s →* Lˣ) (ht : ∀ p : ℕ, p.Prime → KummerTest t p)
    (n : ℕ) (hn : 0 < n) : KummerTest t n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u y he
    by_cases hn1 : n = 1
    · exact ⟨u,by simp [hn1]⟩
    obtain ⟨p,hp,m,rfl⟩ := Nat.exists_prime_and_dvd hn1
    have hm : 0 < m := Nat.pos_of_mul_pos_left hn
    have hlt : m < p*m := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hm
    rw [Nat.mul_comm, pow_mul] at he
    obtain ⟨v,rfl⟩ := ht p hp u _ he
    rw [ofAdd_nsmul,map_pow] at he
    obtain ⟨r,hr⟩ := power_of_unity C hp.pos hm
      (show (t (ofAdd v) / y^m)^p = 1 by rw [div_pow,he,div_self'])
    obtain ⟨w,rfl⟩ := ih m hlt hm v (r*y)
      (by rw [mul_pow,hr,div_mul_cancel])
    exact ⟨w, (mul_smul p m w).symm⟩

theorem outside_minor (t : Lattice s →* Lˣ) (v : Lˣ →* Lattice s)
    (A : Matrix (Fin s) (Fin s) ℤ)
    (hv : ∀ u, v (t (ofAdd u)) = ofAdd (A.mulVec u)) {p : ℕ}
    (hp : p.Prime) (hd : ¬ p ∣ A.det.natAbs) : KummerTest t p := by
  intro u y he
  have h : A.mulVec u = p • (v y).toAdd := by
    apply Multiplicative.ofAdd.injective
    rw [← hv,he,map_pow,ofAdd_nsmul,ofAdd_toAdd]
  have hg := congrArg A.adjugate.mulVec h
  rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,
    Matrix.one_mulVec,Matrix.mulVec_smul] at hg
  have hdv (i) : (p : ℤ) ∣ u i := by
    have hmul : (p : ℤ) ∣ A.det * u i := by
      exact ⟨(A.adjugate.mulVec (v y).toAdd) i,by
        simpa only [Pi.smul_apply,smul_eq_mul,nsmul_eq_mul] using congrFun hg i⟩
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast] at hmul ⊢
    rw [Int.natAbs_mul] at hmul
    exact (hp.dvd_mul.mp hmul).resolve_left hd
  choose a ha using hdv
  exact ⟨a, funext fun i => by simpa [nsmul_eq_mul] using ha i⟩

theorem finite_kummer_test (C : Type) [Field C] [IsAlgClosed C] [Algebra C L]
    (t : Lattice s →* Lˣ) (v : Lˣ →* Lattice s)
    (A : Matrix (Fin s) (Fin s) ℤ) (hA : A.det ≠ 0)
    (hv : ∀ u, v (t (ofAdd u)) = ofAdd (A.mulVec u)) :
    (∀ n : ℕ, 0 < n → KummerTest t n) ↔
    (∀ p ∈ A.det.natAbs.primeFactors, KummerTest t p) := by
  constructor
  · exact fun h p hp => h p (Nat.mem_primeFactors.mp hp).1.pos
  intro h
  apply prime_to_all C
  intro p hp
  by_cases hd : p ∣ A.det.natAbs
  · exact h p (Nat.mem_primeFactors.mpr ⟨hp,hd,Int.natAbs_ne_zero.mpr hA⟩)
  exact outside_minor t v A hv hp hd

theorem common_power_trivial {α : Type} [Fintype α]
    (ρ : Lattice s →* Equiv.Perm α) :
    ∃ n : ℕ, 0 < n ∧ ∀ u : Fin s → ℤ, ρ (ofAdd (n • u)) = 1 := by
  classical
  refine ⟨Fintype.card (Equiv.Perm α),Fintype.card_pos,?_⟩
  intro u
  rw [ofAdd_nsmul,map_pow,pow_card_eq_one]

end RPH
