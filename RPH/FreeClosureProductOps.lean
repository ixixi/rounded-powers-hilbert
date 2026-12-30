module

public import RPH.FreeClosureAction
public import RPH.FreeClosurePairSpec

@[expose] public section


/-! Ordered lifts with prescribed product and twisted exchanges. -/
noncomputable section
open scoped Classical
open Finset
namespace RPH.FreeClosure
open Coordinate

variable {s d N : ℕ} {R L : Type} [CommRing R] [Algebra ℂ R]
  [CommRing L] [Algebra ℂ L]

abbrev Index (s : ℕ) := Fin s ⊕ Unit

def fill (ρ : ℂˣ) (y : Fin s → Rˣ) : Index s → Rˣ :=
  Sum.elim y (fun _ => cunit _ ρ / ∏ i, y i)

theorem fill_product (ρ : ℂˣ) (y : Fin s → Rˣ) : ∏ i, fill ρ y i = cunit _ ρ := by
  rw [Fintype.prod_sum_type]
  simp [fill]

theorem recover (ρ : ℂˣ) (y : Index s → Rˣ) (hy : ∏ i, y i = cunit _ ρ) :
    fill ρ (y ∘ Sum.inl) = y := by
  funext k
  cases k with
  | inl i => rfl
  | inr u =>
    cases u
    simp only [Fintype.prod_sum_type,Fintype.prod_unique] at hy
    exact (div_eq_iff_eq_mul.mpr (hy.symm.trans (mul_comm _ _)))

theorem fill_map (f : R →ₐ[ℂ] L) (ρ : ℂˣ) (y : Fin s → Rˣ) :
    push f ∘ fill ρ y = fill ρ (push f ∘ y) := by
  funext i
  cases i with
  | inl i => rfl
  | inr u => simp [fill,map_prod]

def powered {I : Type} (N : ℕ) (y : I → Rˣ) (i : I) : R := ↑(y i ^ N)

theorem powered_map {I : Type} (f : R →ₐ[ℂ] L) (N : ℕ) (y : I → Rˣ) :
    f ∘ powered N y = powered N (push f ∘ y) := by
  funext i
  simp [powered]

section
variable {I : Type} [DecidableEq I]

def twist (a : ℂˣ) (i j : I) (y : I → Rˣ) (k : I) : Rˣ :=
  (if k = i then cunit R a else 1) * (if k = j then (cunit R a)⁻¹ else 1) *
    y (Equiv.swap i j k)

theorem twist_product [Fintype I] (a : ℂˣ) (i j : I) (y : I → Rˣ) :
    ∏ k, twist a i j y k = ∏ k, y k := by
  simp only [twist,prod_mul_distrib,Fintype.prod_ite_eq',mul_inv_cancel,one_mul]
  exact Equiv.prod_comp _ y

theorem twist_map (f : R →ₐ[ℂ] L) (a : ℂˣ) (i j : I) (y : I → Rˣ) :
    push f ∘ twist a i j y = twist a i j (push f ∘ y) := by
  funext k
  simp [twist,apply_ite (push f)]

theorem twist_powered (a : ℂˣ) (ha : a ^ N = 1) (i j : I) (y : I → Rˣ) :
    powered N (twist a i j y) = powered N y ∘ Equiv.swap i j := by
  funext k
  simp only [powered,twist,mul_pow,ite_pow,inv_pow,← map_pow,ha,map_one,one_pow,inv_one,
    ite_self,one_mul,Function.comp_apply]

theorem twist_fixed (a : ℂˣ) (i j : I) (hij : i ≠ j) (y : I → Rˣ)
    (h : y i = cunit R a * y j) : twist a i j y = y := by
  funext k
  by_cases hi : k = i
  · simp [twist,hi,hij,h]
  by_cases hj : k = j
  · simp [twist,hj,hij.symm,h]
  simp [twist,hi,hj,Equiv.swap_apply_of_ne_of_ne hi hj]

theorem send_pair (i j a b : I) (hij : i ≠ j) (hab : a ≠ b) :
    ∃ π : Equiv.Perm I, π i = a ∧ π j = b := by
  let e := Equiv.swap i a
  have he : e j ≠ a := by rw [← show e i = a by simp [e]]; exact e.injective.ne hij.symm
  refine ⟨Equiv.swap (e j) b * e,?_,by simp⟩
  rw [Equiv.Perm.mul_apply,show e i = a by simp [e],Equiv.swap_apply_of_ne_of_ne he.symm hab]

end
end RPH.FreeClosure
