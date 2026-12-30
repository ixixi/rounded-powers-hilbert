module

public import RPH.Regular

@[expose] public section


/-! Monic families with a moving constant or linear coefficient. -/
noncomputable section
open Polynomial
namespace RPH.Critical

variable {R S K : Type} [CommRing R] [CommRing S] [Field K] [CharZero K]
variable {d k : ℕ}

def tail (d : ℕ) (v : Fin k → R) : R[X] :=
  ∑ i, C (v i) * X^(d-(i.val+1))

def form (d : ℕ) (v : Fin (d-1) → R) : R[X] := X^d + tail d v

def prodForm (d : ℕ) (c : R) (v : Fin (d-2) → R) : R[X] := X^d + (tail d v + C c)

def numer (G : R[X]) : R[X] := X * G.derivative - G

theorem form_map (d : ℕ) (v : Fin (d-1) → R) (φ : R →+* S) :
    (form d v).map φ = form d (fun i => φ (v i)) := by
  simp [form,tail,Polynomial.map_sum]

theorem prodForm_map (d : ℕ) (c : R) (v : Fin (d-2) → R) (φ : R →+* S) :
    (prodForm d c v).map φ = prodForm d (φ c) (fun i => φ (v i)) := by
  simp [prodForm,tail,Polynomial.map_sum]

theorem numer_map (G : R[X]) (φ : R →+* S) :
    (numer G).map φ = numer (G.map φ) := by
  rw [numer,numer,Polynomial.map_sub,Polynomial.map_mul,map_X,derivative_map]

theorem tail_small (hd : 2 ≤ d) (v : Fin k → R) : (tail d v).natDegree < d :=
  lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := d-1) fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (by omega)) (by omega)

theorem tail_zero (hk : k < d) (v : Fin k → R) : (tail d v).eval 0 = 0 := by
  rw [tail,eval_finsetSum]
  exact Finset.sum_eq_zero fun i _ => by
    rw [eval_mul,eval_pow,eval_X,zero_pow (by omega),mul_zero]

omit [CharZero K] in
theorem form_degree (hd : 2 ≤ d) (v : Fin (d-1) → K) : (form d v).natDegree = d := by
  rw [form,natDegree_add_eq_left_of_natDegree_lt,natDegree_X_pow]
  rw [natDegree_X_pow]
  exact tail_small hd _

theorem form_zero (hd : 2 ≤ d) (v : Fin (d-1) → R) : (form d v).eval 0 = 0 := by
  rw [form,eval_add,eval_pow,eval_X,zero_pow (by omega),tail_zero (by omega),zero_add]

theorem prodForm_zero (hd : 2 ≤ d) (c : R) (v : Fin (d-2) → R) :
    (prodForm d c v).eval 0 = c := by
  rw [prodForm,eval_add,eval_pow,eval_X,zero_pow (by omega),eval_add,tail_zero (by omega),
    eval_C,zero_add,zero_add]

omit [CharZero K] in
theorem prodForm_shape (hd : 2 ≤ d) (c : K) (v : Fin (d-2) → K) :
    (prodForm d c v).Monic ∧ (prodForm d c v).natDegree = d := by
  have hl : (tail d v + C c).natDegree < d :=
    (natDegree_add_le _ _).trans_lt (max_lt (tail_small hd _) (by simp; omega))
  unfold prodForm
  refine ⟨monic_X_pow_add ((degree_lt_degree ?_).trans_eq (degree_X_pow d)),?_⟩
  · rwa [natDegree_X_pow]
  · rw [natDegree_add_eq_left_of_natDegree_lt,natDegree_X_pow]
    rwa [natDegree_X_pow]

theorem numer_degree (hd : 2 ≤ d) {G : K[X]} (hm : G.Monic) (he : G.natDegree = d) :
    (numer G).natDegree = d := by
  have hc : G.coeff d = 1 := he ▸ hm.coeff_natDegree
  refine le_antisymm ((natDegree_sub_le _ _).trans (max_le ?_ he.le)) (le_natDegree_of_ne_zero ?_)
  · apply (natDegree_mul_le).trans
    rw [natDegree_X,natDegree_derivative,he]
    omega
  · have hc' := coeff_X_mul G.derivative (d-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d),coeff_derivative,
      Nat.sub_add_cancel (by omega : 1 ≤ d),hc,one_mul] at hc'
    rw [numer,coeff_sub,hc',hc,add_sub_cancel_right]
    exact Nat.cast_ne_zero.mpr (by omega)

theorem numer_zero (G : R[X]) : (numer G).eval 0 = -G.eval 0 := by
  simp [numer]

omit [CharZero K] in
theorem prod_value {G : K[X]} (hc : G.eval 0 ≠ 0) {x : K} (hx : (numer G).eval x = 0) :
    x ≠ 0 ∧ (-G.derivative).eval x = -G.eval x / x := by
  have hn : x ≠ 0 := by
    rintro rfl
    exact hc (neg_eq_zero.mp ((numer_zero G).symm.trans hx))
  rw [numer,eval_sub,eval_mul,eval_X,sub_eq_zero] at hx
  exact ⟨hn,by rw [eval_neg,← hx,neg_div,mul_div_cancel_left₀ _ hn]⟩

end RPH.Critical
