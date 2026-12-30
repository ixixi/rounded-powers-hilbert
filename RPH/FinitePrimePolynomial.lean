module

public import RPH.FinitePrimeTests
public import RPH.Groups
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Tactic.ComputeDegree

@[expose] public section


/-! Relate the exact modular arithmetic to divisibility in the
polynomial ring, using the quotient even for a reducible quintic. -/
open Polynomial RPH.FinitePrimeKernel RPH.FinitePrimeSound RPH.FinitePrimeTests
noncomputable section
namespace RPH.FinitePrimePolynomial

variable (R : Type) [CommRing R]
def part (v : V) : R[X] :=
  C (v.a:R) + C (v.b:R) * X + C (v.c:R) * X^2 + C (v.d:R) * X^3 + C (v.e:R) * X^4
def poly (v : V) : R[X] := X^5 + part R v

theorem part_bound (v : V) : (part R v).natDegree ≤ 4 := by
  unfold part
  compute_degree!

theorem poly_monic [Nontrivial R] (v : V) : (poly R v).Monic := by
  apply monic_X_pow_add
  exact (degree_le_natDegree).trans_lt (by exact_mod_cast Nat.lt_succ_of_le (part_bound R v))

theorem poly_degree [Nontrivial R] (v : V) : (poly R v).natDegree = 5 := by
  rw [poly,natDegree_add_eq_left_of_natDegree_lt,natDegree_X_pow]
  rw [natDegree_X_pow]
  exact Nat.lt_succ_of_le (part_bound R v)

theorem poly_map {S : Type} [CommRing S] (φ : R →+* S) (v : V) :
    (poly R v).map φ = poly S v := by simp [poly,part]

theorem poly_aeval {S : Type} [CommRing S] [Algebra R S] (z : S) (v : V) :
    aeval z (poly R v) = z^5+val v z := by simp [poly,part,val]

theorem poly_eval (z : R) (v : V) :
    eval z (poly R v) = z^5+val v z := by simp [poly,part,val]

theorem rational (m : ℕ) :
    poly ℚ (coeffs m) =
      Groups.rationalFamily (fun i : Fin 5 => ⌊((3:ℝ)/2)^((i.val+1)*m)⌋) := by
  have hval : FiniteSquares.value = FinitePrimeKernel.value := rfl
  simp [Groups.rationalFamily,Groups.monicFamily,Fin.sum_univ_succ,FiniteSquares.value_floor,
    hval,FinitePrimeKernel.coeffs,poly,part]
  ring

theorem at_one : poly ℚ (coeffs 1) =
    X^5 + X^4 + 2*X^3 + 3*X^2 + 5*X + 7 := by
  norm_num [poly,part,FinitePrimeKernel.coeffs,FinitePrimeKernel.value,C_ofNat]
  ring

variable {p : ℕ} [Fact (Nat.Prime p)]

theorem part_eq {v : V} (hv : bounded v p) (he : part (ZMod p) v = X) : v = x := by
  have eq (n : ℕ) := congrArg (fun F : (ZMod p)[X] => F.coeff n) he
  have h₀ := eq 0
  have h₁ := eq 1
  have h₂ := eq 2
  have h₃ := eq 3
  have h₄ := eq 4
  simp [part,coeff_X] at h₀ h₁ h₂ h₃ h₄
  have hi := CharP.natCast_injOn_Iio (ZMod p) p
  have hp := (Fact.out : Nat.Prime p).one_lt
  rcases hv with ⟨ha,hb,hc,hd,he'⟩
  have ha' : v.a = 0 := hi ha (by exact Nat.zero_lt_of_lt hp) (by simpa using h₀)
  have hb' : v.b = 1 := hi hb hp (by simpa using h₁)
  have hc' : v.c = 0 := hi hc (by exact Nat.zero_lt_of_lt hp) (by simpa using h₂)
  have hd' : v.d = 0 := hi hd (by exact Nat.zero_lt_of_lt hp) (by simpa using h₃)
  have he'' : v.e = 0 := hi he' (by exact Nat.zero_lt_of_lt hp) (by simpa using h₄)
  cases v
  simp_all [x]

theorem divides_iff (g : V) (hc : p < 300) (n : ℕ) :
    (poly (ZMod p) g ∣ X^(p^n) - X) ↔
      (digits p (FinitePrimeKernel.iterate p (code p (g.res p)) n) == x) = true := by
  let f := poly (ZMod p) g
  have hd : f.natDegree = 5 := poly_degree _ _
  let : Nontrivial (AdjoinRoot f) :=
    (AdjoinRoot.nontrivial_iff_of_monic (poly_monic (ZMod p) g)).mpr
      (natDegree_pos_iff_degree_pos.mp (by rw [poly_degree];decide))
  let : CharP (AdjoinRoot f) p := charP_of_injective_algebraMap
    (algebraMap (ZMod p) (AdjoinRoot f)).injective p
  let z := AdjoinRoot.root f
  have hz : z^5+val (g.res p) z = 0 := by
    rw [val_res,← poly_aeval (ZMod p) z]
    exact (AdjoinRoot.aeval_eq f).trans (AdjoinRoot.mk_eq_zero.mpr dvd_rfl)
  let v := digits p (FinitePrimeKernel.iterate p (code p (g.res p)) n)
  have hp := (Fact.out : Nat.Prime p).pos
  have eq : aeval z (part (ZMod p) v) = z^(p^n) := by
    simpa [part,val] using iterate_ok hc (res_bounded _ hp) hz n
  change f ∣ _ ↔ (v == x) = true
  rw [← AdjoinRoot.mk_eq_zero,← AdjoinRoot.aeval_eq]
  change aeval z _ = 0 ↔ _
  rw [map_sub,map_pow,aeval_X,← eq,sub_eq_zero]
  constructor
  · intro h
    have hdiv : f ∣ part (ZMod p) v - X := by
      rw [← AdjoinRoot.mk_eq_zero,← AdjoinRoot.aeval_eq]
      change aeval z _ = 0
      rw [map_sub,aeval_X,h,sub_self]
    have hn : part (ZMod p) v - X = 0 := by
      by_contra hh
      have ht := (natDegree_le_of_dvd hdiv hh).trans (natDegree_sub_le _ _)
      rw [hd,natDegree_X] at ht
      have hd' := part_bound (ZMod p) v
      omega
    have hv : bounded v p :=
      ⟨Nat.mod_lt _ hp,Nat.mod_lt _ hp,Nat.mod_lt _ hp,Nat.mod_lt _ hp,Nat.mod_lt _ hp⟩
    rw [part_eq hv (sub_eq_zero.mp hn)]
    rfl
  · intro h
    rw [check_eq h]
    simp [part,x]

end RPH.FinitePrimePolynomial
