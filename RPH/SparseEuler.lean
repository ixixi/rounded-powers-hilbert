module

public import RPH.SparseMonomial
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section


/-! Logarithmic gradients in the Laurent ring. -/
noncomputable section
open scoped Classical
open RPH.Laurent AddMonoidAlgebra Finset
namespace RPH.Sparse
variable {s : ℕ} {I : Type}

def weight (i : Fin s) : Exponent s 0 →+ ℤ where
  toFun := atIdx i
  map_zero' := rfl
  map_add' _ _ := rfl

theorem exp_ext {x y : Exponent s 0} (h : ∀ i, atIdx i x = atIdx i y) : x = y := by
  apply ofLex.injective
  apply Prod.ext
  · exact ofLex.injective (funext h)
  · exact Subsingleton.elim _ _

def euler (i : Fin s) : R s →+ R s where
  toFun f := ofCoeff (Finsupp.onFinset f.coeff.support
    (fun u => (atIdx i u : ℂ) * f.coeff u) (fun u hu => Finsupp.mem_support_iff.mpr
      (right_ne_zero_of_mul hu)))
  map_zero' := by
    ext x
    change (atIdx i x : ℂ) * (0 : ℂ) = 0
    rw [mul_zero]
  map_add' f g := by
    ext x
    change (atIdx i x : ℂ) * (f.coeff x + g.coeff x) = (atIdx i x : ℂ) * f.coeff x +
      (atIdx i x : ℂ) * g.coeff x
    rw [mul_add]

theorem euler_coeff (i : Fin s) (f : R s) (x : Exponent s 0) :
    (euler i f).coeff x = (atIdx i x : ℂ) * f.coeff x := rfl

theorem euler_single (i : Fin s) (x : Exponent s 0) (c : ℂ) :
    euler i (single x c) = single x ((atIdx i x : ℂ) * c) := by
  ext u
  rw [euler_coeff,coeff_single,coeff_single,Finsupp.single_apply,Finsupp.single_apply]
  split <;> simp_all

theorem euler_const (i : Fin s) (c : ℂ) :
    euler i (algebraMap ℂ (R s) c) = 0 := by
  change euler i (single 0 c) = 0
  rw [euler_single,show atIdx i 0 = 0 from rfl]
  simp

theorem euler_mul (i : Fin s) (f g : R s) :
    euler i (f * g) = f * euler i g + g * euler i f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f h hf hh => rw [add_mul,map_add,map_add,hf,hh]; ring
  | single x c =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add g h hg hh => rw [mul_add,map_add,map_add,hg,hh]; ring
    | single y d =>
      rw [single_mul_single,euler_single,euler_single,euler_single,
        single_mul_single,single_mul_single,add_comm y x,← single_add]
      have he : atIdx i (x+y) = atIdx i x + atIdx i y := rfl
      rw [he,Int.cast_add]
      congr 1
      ring

theorem euler_comm (i j : Fin s) (h : R s) : euler i (euler j h) = euler j (euler i h) := by
  ext u
  simp only [euler_coeff,mul_left_comm]

def grad (h : R s) (i : Fin s) := euler i h

theorem grad_mul (f g : R s) : grad (f*g) = f • grad g + g • grad f :=
  funext fun i => euler_mul i f g

theorem grad_add (f g : R s) : grad (f+g) = grad f + grad g :=
  funext fun i => map_add (euler i) f g

theorem grad_const (c : ℂ) : grad (algebraMap ℂ (R s) c) = 0 :=
  funext fun i => euler_const i c

theorem grad_adjoin {S : Set (R s)} {W : Submodule (R s) (Fin s → R s)}
    (hs : ∀ x ∈ S, grad x ∈ W)
    {g : R s} (hg : g ∈ Algebra.adjoin ℂ S) : grad g ∈ W := by
  induction hg using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap c => rw [grad_const]; exact W.zero_mem
  | add x y _ _ hx hy => rw [grad_add]; exact W.add_mem hx hy
  | mul x y _ _ hx hy => rw [grad_mul]; exact W.add_mem (W.smul_mem _ hy) (W.smul_mem _ hx)

open Polynomial

theorem grad_poly (S : Subalgebra ℂ (R s)) (W : Submodule (R s) (Fin s → R s))
    (hs : ∀ x ∈ S, grad x ∈ W) (h : R s) (p : Polynomial S) :
    grad (aeval h p) - aeval h (derivative p) • grad h ∈ W := by
  induction p using Polynomial.induction_on with
  | C c =>
    rw [aeval_C,derivative_C,map_zero,zero_smul,sub_zero]
    exact hs _ c.property
  | add p q hp hq =>
    rw [map_add,grad_add,map_add,map_add,add_smul,add_sub_add_comm]
    exact W.add_mem hp hq
  | monomial n c hp =>
    rw [pow_succ,← mul_assoc]
    rw [map_mul,aeval_X,grad_mul,derivative_mul,derivative_X,mul_one,map_add,map_mul _ (derivative _),aeval_X,
      add_smul,mul_comm (aeval h (derivative _)),mul_smul,add_comm (_ • grad h),
      add_sub_add_right_eq_sub,← smul_sub]
    exact W.smul_mem _ hp

theorem grad_alg {S : Subalgebra ℂ (R s)} {W : Submodule (R s) (Fin s → R s)}
    (hs : ∀ x ∈ S, grad x ∈ W) (h : R s) (hh : IsAlgebraic S h) :
    ∃ D : R s, D ≠ 0 ∧ D • grad h ∈ W := by
  let : CharZero S := charZero_of_injective_ringHom (algebraMap ℂ S).injective
  let P (n : ℕ) := ∃ p : Polynomial S, p.natDegree = n ∧ p ≠ 0 ∧ aeval h p = 0
  have hex : ∃ n, P n := by
    obtain ⟨p,hp,hph⟩ := hh
    exact ⟨_,p,rfl,hp,hph⟩
  obtain ⟨p,hp,hpn,hph⟩ := Nat.find_spec hex
  have hd : p.natDegree ≠ 0 := by
    intro hc
    rw [eq_C_of_natDegree_eq_zero hc,aeval_C] at hph
    have hz : p.coeff 0 = 0 := Subtype.ext hph
    exact hpn (by rw [eq_C_of_natDegree_eq_zero hc,hz,map_zero])
  refine ⟨aeval h (derivative p),?_,?_⟩
  · intro hz
    apply Nat.find_min hex (show (derivative p).natDegree < Nat.find hex by rw [← hp]; exact natDegree_derivative_lt hd)
    exact ⟨_,rfl,derivative_ne_zero.mpr hd,hz⟩
  · have hW := grad_poly S W hs h p
    rw [hph,show grad (0 : R s) = 0 from funext fun i => map_zero (euler i),zero_sub] at hW
    exact W.neg_mem_iff.mp hW

end RPH.Sparse
