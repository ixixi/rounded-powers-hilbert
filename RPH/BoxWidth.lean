module

public import RPH.BoxCount
public import RPH.Limits

@[expose] public section


/-! Exact slices give both a volume bound and a bound on a strip of fixed width. -/
noncomputable section
open RPH.Laurent Filter
open scoped Classical Topology
namespace RPH.Box
variable {s l L B q : ℕ}

theorem deg_le {I : Fin l → ℕ} {r : ℕ} (h : I ∈ nats l r) : deg I ≤ l*r := by
  simpa [deg] using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => (mem_nats _ _).mp h i)

theorem count_lower (s l L B : ℕ) :
    B^(s+l) ≤ (L*l+1)^(s+l) * (region s l L B).card := by
  let r := B / (L*l+1)
  have hr : (L*l+1)*r ≤ B := Nat.mul_div_le _ _
  have hr' : B ≤ (L*l+1)*(r+1) :=
    (Nat.lt_mul_div_succ B (Nat.succ_pos (L*l))).le
  have sub : nats l r ⊆ degrees l L B := by
    intro I hI
    have ht := Nat.mul_le_mul_left L (deg_le hI)
    rw [← mul_assoc] at ht
    rw [add_mul,one_mul] at hr
    refine Finset.mem_filter.mpr ⟨(mem_nats _ _).mpr fun i => ?_,ht.trans ((Nat.le_add_right _ _).trans hr)⟩
    exact ((mem_nats _ _).mp hI i).trans (by omega)
  apply (Nat.pow_le_pow_left hr' (s+l)).trans
  rw [mul_pow,card_region]
  apply Nat.mul_le_mul_left
  calc
    (r+1)^(s+l) = ∑ _I ∈ nats l r, (r+1)^s := by
      rw [Finset.sum_const,smul_eq_mul,card_nats,pow_add,mul_comm]
    _ ≤ ∑ I ∈ nats l r, (2*(B-L*deg I)+1)^s := by
      apply Finset.sum_le_sum
      intro I hi
      have ht := Nat.mul_le_mul_left L (deg_le hi)
      rw [← mul_assoc] at ht
      rw [add_mul,one_mul] at hr
      exact Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)

theorem count_upper (s l L B : ℕ) : (region s l L B).card ≤ (2*B+1)^(s+l) := by
  rw [card_region,pow_add,mul_comm]
  have hd : (degrees l L B).card ≤ (2*B+1)^l := by
    apply (Finset.card_le_card (Finset.filter_subset _ (nats l B))).trans
    rw [card_nats]
    exact Nat.pow_le_pow_left (by omega) _
  refine le_trans (Finset.sum_le_sum (fun I _ => Nat.pow_le_pow_left
    (show 2*(B-L*deg I)+1 ≤ 2*B+1 by omega) s)) ?_
  rw [Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hd

theorem slice_bound {a b m : ℕ} (ha : a ≤ m) (hb : b ≤ m) (hab : a ≤ b + q)
    (s : ℕ) : a^s ≤ b^s + s*q*m^(s-1) := by
  induction s with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.add_sub_cancel]
    have h : a^n*a ≤ (b^n + n*q*m^(n-1))*a := Nat.mul_le_mul_right _ ih
    rw [add_mul] at h
    refine h.trans ?_
    have hh : n*q*m^(n-1)*a ≤ n*q*m^n := by
      cases n with
      | zero => simp
      | succ t =>
        rw [Nat.add_sub_cancel,pow_succ m t,← mul_assoc]
        exact Nat.mul_le_mul_left _ ha
    have hh' := Nat.mul_le_mul_right q (Nat.pow_le_pow_left hb n)
    have h₂ := Nat.mul_le_mul_left (b^n) hab
    nlinarith only [h₂,hh,hh']

def length (L B : ℕ) (I : Fin l → ℕ) : ℕ :=
  if L * deg I ≤ B then 2*(B-L*deg I)+1 else 0

theorem counts_as_sum (hs : 0 < s) (hL : 0 < L) {M : ℕ} (hB : B ≤ M) :
    (region s l L B).card = ∑ I ∈ nats l M, (length L B I)^s := by
  rw [card_region]
  have sub : degrees l L B ⊆ nats l M := by
    intro I hi
    have h := (Finset.mem_filter.mp hi).1
    exact (mem_nats _ _).mpr (fun i => ((mem_nats _ _).mp h i).trans hB)
  rw [← Finset.sum_subset sub (f := fun I => (length L B I)^s)]
  · exact Finset.sum_congr rfl fun I hi => by
      rw [length,ite_eq_left ((mem_degrees hL I).mp hi)]
  · intro I _ hi
    rw [length,ite_eq_right (mt (mem_degrees hL I).mpr hi),zero_pow hs.ne']

theorem strip (hs : 0 < s) (hL : 0 < L) (l B q : ℕ) :
    (region s l L B).card ≤ (region s l L (B-q)).card +
      s*(2*q)*(2*B+1)^(s+l-1) := by
  rw [counts_as_sum hs hL (le_refl B),counts_as_sum hs hL (Nat.sub_le B q)]
  let k := s*(2*q)*(2*B+1)^(s-1)
  have h (I : Fin l → ℕ) (_ : I ∈ nats l B) :
      (length L B I)^s ≤ (length L (B-q) I)^s + k := by
    apply slice_bound (m := 2*B+1)
    · unfold length; split <;> omega
    · unfold length; split <;> omega
    · unfold length; split <;> split <;> omega
  apply (Finset.sum_le_sum h).trans
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,card_nats,
    show s+l-1 = s-1+l by omega,pow_add,← mul_assoc (s*(2*q)),mul_comm k]
  exact add_le_add le_rfl (Nat.mul_le_mul_right k (Nat.pow_le_pow_left (show B+1 ≤ 2*B+1 by omega) l))

end RPH.Box
