module

public import RPH.CriticalValues

@[expose] public section


/-! Polynomial tests for simplicity, marked values and translated branch sets. -/
noncomputable section
open Polynomial
namespace RPH.Critical
variable {R S K : Type} [CommRing R] [CommRing S] [Field K] [IsAlgClosed K] [CharZero K]
variable {m n : ℕ} {H V : K[X]}

def disc (m : ℕ) (P : R[X]) := resultant P P.derivative m (m-1)

theorem disc_map (m : ℕ) (P : R[X]) (φ : R →+* S) :
    φ (disc m P) = disc m (P.map φ) := by
  rw [disc,disc,← resultant_map_map,derivative_map]

theorem disc_test (hm : 0 < m) (hh : H.natDegree = m) (hv : V.natDegree ≤ n) :
    disc m (values m n H V) ≠ 0 ↔ Simple H V := by
  let P := values m n H V
  have h : P.natDegree = m := (values_spec hm hh hv).1
  have hp : P ≠ 0 := by intro he; simp [he] at h; omega
  have he : disc m P = resultant P P.derivative := by
    rw [disc,natDegree_derivative,h]
  rw [← simple_iff hm hh hv,he,ne_eq,resultant_eq_zero_iff,separable_def]
  rw [and_iff_right (Or.inl hp),not_not]

omit [CharZero K] in
theorem avoid_test (hm : 0 < m) (hh : H.natDegree = m) (hv : V.natDegree ≤ n) (z : K) :
    (values m n H V).eval z ≠ 0 ↔ ∀ x, H.eval x = 0 → V.eval x ≠ z := by
  simp only [ne_eq,value_iff hm hh hv,not_exists,not_and]

def shift (m : ℕ) (P : R[X]) (a : R) := resultant P (P.comp (X + C a)) m m

theorem shift_map (m : ℕ) (P : R[X]) (a : R) (φ : R →+* S) :
    φ (shift m P a) = shift m (P.map φ) (φ a) := by
  rw [shift,shift,← resultant_map_map,Polynomial.map_comp,Polynomial.map_add,map_X,map_C]

omit [CharZero K] in
theorem shift_iff (hm : 0 < m) (hh : H.natDegree = m) (a : K) :
    shift m H a ≠ 0 ↔ ∀ z, H.eval z = 0 → H.eval (z+a) ≠ 0 := by
  have hn : H ≠ 0 := by intro h; simp [h] at hh; omega
  have he : shift m H a = resultant H (H.comp (X + C a)) := by
    rw [shift,natDegree_comp,natDegree_X_add_C,mul_one,hh]
  rw [he,ne_eq,resultant_eq_zero_iff, isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K]
  rw [and_iff_right (Or.inl hn),not_not]
  change (∀ z : K, H.eval z ≠ 0 ∨ (H.comp (X + C a)).eval z ≠ 0) ↔ _
  simp only [eval_comp,eval_add,eval_X,eval_C]
  exact forall_congr' fun _ => or_iff_not_imp_left.trans (by simp)

omit [CharZero K] in
theorem shift_test (hm : 0 < m) (hh : H.natDegree = m) (hv : V.natDegree ≤ n) (a : K) :
    shift m (values m n H V) a ≠ 0 ↔
      ∀ x y, H.eval x = 0 → H.eval y = 0 → V.eval x - V.eval y ≠ a := by
  rw [shift_iff hm (values_spec hm hh hv).1]
  constructor
  · intro h x y hx hy he
    apply h (V.eval y) ((value_iff hm hh hv _).mpr ⟨y,hy,rfl⟩)
    exact (value_iff hm hh hv _).mpr ⟨x,hx,sub_eq_iff_eq_add'.mp he⟩
  · intro h z hz hza
    obtain ⟨x,hx,he⟩ := (value_iff hm hh hv _).mp hza
    obtain ⟨y,hy,rfl⟩ := (value_iff hm hh hv _).mp hz
    exact h x y hx hy (sub_eq_iff_eq_add'.mpr he)

omit [CharZero K] in
theorem count (h : H.Separable) (hh : H.natDegree = m) :
    (H.rootSet K).ncard = m := by
  rw [← Set.fintypeCard_eq_ncard,card_rootSet_eq_natDegree h (IsAlgClosed.splits _),hh]

end RPH.Critical
