module

public import RPH.BoxSpace
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section


/-! The three polynomial charts in the finite Laurent-basis calculation.
Coordinates are Laurent and affine exponents, in that order. -/
noncomputable section
open RPH.Laurent RPH.Box AddMonoidAlgebra
open scoped Classical

namespace RPH.FiniteMatrix

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

abbrev K := ZMod 101
abbrev X := Exponent 1 1
abbrev R := RingOf K 1 1

def ix (u : ℤ) (i : ℕ) : X := point (fun _ => u) (fun _ => i)

@[simp] theorem ix_eq {u v : ℤ} {i j : ℕ} :
    ix u i = ix v j ↔ u = v ∧ i = j := by
  constructor
  · exact fun h => ⟨congrArg (fun x : X => tor x 0) h, congrArg (fun x : X => aff x 0) h⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem ix_add (u v : ℤ) (i j : ℕ) : ix u i + ix v j = ix (u+v) (i+j) := rfl

theorem ix_le {u v : ℤ} {i j : ℕ} :
    ix u i ≤ ix v j ↔ u < v ∨ u = v ∧ i ≤ j := by
  rw [Prod.Lex.le_iff, Pi.Lex.lt_iff_of_unique, Pi.lex_le_iff_of_unique]
  change u < v ∨ toLex (fun _ : Fin 1 => u) = toLex (fun _ : Fin 1 => v) ∧ i ≤ j ↔ _
  simp [funext_iff]

def terms (v : Fin 3) : Finset X :=
  if v = 0 then {ix 2 1,ix 2 0}
  else if v = 1 then {ix 2 1,ix 3 0,ix 1 0,ix 2 0}
  else {ix 2 1,ix 3 0,ix 2 0}

def F (v : Fin 3) : R := ∑ x ∈ terms v, single x 1

def Q (v : Fin 3) : R :=
  if v = 0 then -single (ix 1 0) 1 else if v = 1 then single (ix (-1) 0) 1 else 0

theorem translate (v : Fin 3) :
    F v = single (ix 2 0) 1 *
      (single (ix 0 1) 1 + Q v + single (ix 1 0) 1 + 1) := by
  fin_cases v <;>
    norm_num [F,terms,Q,Finset.sum_insert,mul_add,mul_neg,single_mul_single,ix_add] <;> abel

theorem supp_F (v : Fin 3) : (F v).coeff.support = terms v := by
  ext x
  simp [F, Finsupp.mem_support_iff, coeff_sum, Finsupp.finsetSum_apply, Finsupp.single_apply]

def sign (v : Fin 3) : ℤ := if v = 0 then 1 else if v = 1 then -1 else 0

def weight (v : Fin 3) : X →+ ℤ where
  toFun x := sign v * tor x 0
  map_zero' := mul_zero _
  map_add' x y := mul_add _ (tor x 0) (tor y 0)

def top (v : Fin 3) : X := if v = 0 then ix 2 1 else if v = 1 then ix 1 0 else ix 3 0

theorem weight_ix (v : Fin 3) (u : ℤ) (i : ℕ) : weight v (ix u i) = sign v * u := rfl

theorem key_le (v : Fin 3) (x y : X) : key (weight v) x ≤ key (weight v) y ↔
    weight v x < weight v y ∨ weight v x = weight v y ∧ x ≤ y :=
  Prod.Lex.le_iff

theorem lead_F (v : Fin 3) : Leads (weight v) (F v) (top v) := by
  rw [Leads,supp_F]
  fin_cases v <;> norm_num [terms,top,key_le,weight_ix,sign,ix_le]

theorem lead_power (w : X →+ ℤ) {f : R} {x : X} (h : Leads w f x) (n : ℕ) :
    Leads w (f^n) (n • x) := by
  induction n with
  | zero =>
    rw [pow_zero,zero_smul,Leads,one_def,coeff_single,Finsupp.support_single _ one_ne_zero]
    simp
  | succ n ih =>
    rw [pow_succ,succ_nsmul]
    exact ih.mul h

theorem lead (v : Fin 3) (a : ℕ) : Leads (weight v) (F v ^ a) (a • top v) :=
  lead_power _ (lead_F v) a

theorem total_weight : ∑ v, weight v (top v) = 1 := by
  norm_num [Fin.sum_univ_three,top,weight_ix,sign]

def A (a : ℕ) : R := single (ix (2*a) 0) 1

theorem A_inv (a : ℕ) : A a * single (ix (-(2*a)) 0) 1 = 1 := by
  rw [A,single_mul_single,ix_add,add_neg_cancel,zero_add,one_mul,one_def]
  rfl

def correction (a : ℕ) (j : Face 1) : ℤ := if j.2 then 3*a else -(a : ℤ)

theorem form_ix (b : Bool) (u : ℤ) (i : ℕ) :
    forms 1 (0,b) (ix u i) = (if b then u else -u) + i := by
  simp [form_eq, deg, ix, aff, tor, point]

theorem max_F (v : Fin 3) (j : Face 1) :
    (∀ x ∈ (F v).coeff.support, forms 1 j x ≤ correction 1 j) ∧
      (∃ x ∈ (F v).coeff.support, forms 1 j x = correction 1 j) := by
  rw [supp_F]
  rcases j with ⟨k,b⟩
  fin_cases k
  refine ⟨?_,ix 2 1,?_,?_⟩
  · fin_cases v <;> cases b <;> norm_num [terms,form_ix,correction]
  · fin_cases v <;> norm_num [terms]
  · cases b <;> norm_num [form_ix,correction]

theorem max_power (v : Fin 3) (a : ℕ) (j : Face 1) :
    (∀ x ∈ (F v ^ a).coeff.support, forms 1 j x ≤ correction a j) ∧
      (∃ x ∈ (F v ^ a).coeff.support, forms 1 j x = correction a j) := by
  obtain ⟨h,y,hy,hey⟩ := max_F v j
  have hf : F v ≠ 0 := by rintro e; simp [e] at hy
  obtain ⟨x,hx⟩ := exists_lead (forms 1 j) hf
  have he : forms 1 j x = correction 1 j := le_antisymm (h x hx.1) (hey ▸ hx.weight y hy)
  have hn : forms 1 j (a • x) = correction a j := by
    rw [map_nsmul,he,nsmul_eq_mul]
    unfold correction
    split <;> push_cast <;> ring
  have h' := lead_power _ hx a
  exact ⟨fun z hz => (h'.weight z hz).trans_eq hn, _, h'.1, hn⟩

def pair (v : Fin 3) (a : ℕ) (b : Bool) : R := if b then F v ^ a else A a

theorem maxima (v : Fin 3) (a : ℕ) : RowMax (forms 1) (pair v a) (correction a) := by
  constructor
  · intro j b
    cases b
    · simp only [pair, Bool.false_eq_true, ↓reduceIte,A,coeff_single,
        Finsupp.support_single _ one_ne_zero, Finset.mem_singleton]
      rintro x rfl
      rcases j with ⟨k,b⟩
      fin_cases k
      cases b <;> simp [form_ix,correction] <;> omega
    · exact (max_power v a j).1
  · exact fun j => ⟨true,(max_power v a j).2⟩

end RPH.FiniteMatrix
