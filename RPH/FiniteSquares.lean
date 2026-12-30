module

public import RPH.Applications
public import Mathlib.Algebra.Order.Floor.Semifield

@[expose] public section


/-! Complete square table for the discrepancy at 3/2, 1 ≤ m ≤ 10000. -/
namespace RPH.FiniteSquares
open RPH.Applications

def value (m : ℕ) : ℕ := 3^m / 2^m
def delta (m : ℕ) := value (2*m) - value m ^ 2

def bit (p mask d : ℕ) := (mask / 2^(d%p)) % 2 == 1

def masks : List (ℕ × ℕ) := [
  (64, 144680414395695635),
  (3, 3),
  (5, 19),
  (7, 23),
  (11, 571),
  (13, 5659),
  (17, 107287),
  (19, 199411),
  (23, 340831),
  (29, 332473075),
  (31, 303908791),
  (37, 96068509339),
  (41, 1870503675703),
  (43, 3678700564051),
  (47, 4626135339999)]

def possible (d : ℕ) : Bool := masks.all fun p => bit p.1 p.2 d

def listed (m : ℕ) := m == 1 || m == 2 || m == 4 || m == 23
def valid (m : ℕ) : Bool := listed m || !(possible (delta m))

def test (m : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => valid (m+n) && test m n

theorem mask_valid : (masks.all fun p =>
    decide (0 < p.1) && ((List.range p.1).all fun t => bit p.1 p.2 (t^2))) = true := by
  decide +kernel

theorem possible_square (x : ℕ) : possible (x^2) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp mask_valid p hp)
  have hx := List.all_eq_true.mp h.2 (x % p.1)
    (List.mem_range.mpr (Nat.mod_lt _ (of_decide_eq_true h.1)))
  simpa only [bit,← Nat.pow_mod] using hx

theorem test_valid {m k j : ℕ} (h : test m k = true) (hj : j < k) :
    valid (m+j) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [test,Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj|rfl
    · exact ih h.2 hj
    · exact h.1

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem all_checked : ((List.range 100).all fun i => test (100*i+1) 100) = true := by
  decide +kernel

theorem valid_all (m : ℕ) (hl : 1 ≤ m) (hu : m ≤ 10000) : valid m = true := by
  have h := List.all_eq_true.mp all_checked ((m-1)/100) (List.mem_range.mpr (by omega))
  have he := test_valid h (show (m-1)%100 < 100 by omega)
  rwa [show 100*((m-1)/100)+1+(m-1)%100 = m by omega] at he

theorem value_floor (m : ℕ) : ⌊((3:ℝ)/2)^m⌋ = (value m : ℤ) := by
  have he : ((3:ℝ)/2)^m = ((3^m : ℕ) : ℝ) / ((2^m : ℕ) : ℝ) := by
    rw [div_pow]; norm_num
  rw [← Int.natCast_floor_eq_floor (by positivity),he,Nat.floor_div_eq_div]
  rfl

theorem gap_delta (m : ℕ) : gap (3/2) m = (delta m : ℤ) := by
  have hg := (gap_bounds (show (1:ℝ) < 3/2 by norm_num) m).1
  rw [gap,value_floor,value_floor,sub_nonneg] at hg
  have hh : value m ^ 2 ≤ value (2*m) := by exact_mod_cast hg
  rw [gap,value_floor,value_floor,delta,Nat.cast_sub hh,Nat.cast_pow]

theorem nat_table (m r : ℕ) (hl : 1 ≤ m) (hu : m ≤ 10000) :
    delta m = r^2 ↔ (m = 1 ∧ r = 1) ∨ (m = 2 ∧ r = 1) ∨
      (m = 4 ∧ r = 0) ∨ (m = 23 ∧ r = 129) := by
  constructor
  · intro he
    have hv := valid_all m hl hu
    rw [valid,he,possible_square] at hv
    have h : m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 23 := by simpa [listed,or_assoc] using hv
    rcases h with rfl|rfl|rfl|rfl
    · exact .inl ⟨rfl,(Nat.pow_left_inj (by decide : 2 ≠ 0)).mp
        (he.symm.trans (by decide +kernel))⟩
    · exact .inr (.inl ⟨rfl,(Nat.pow_left_inj (by decide : 2 ≠ 0)).mp
        (he.symm.trans (by decide +kernel))⟩)
    · exact .inr (.inr (.inl ⟨rfl,(Nat.pow_left_inj (by decide : 2 ≠ 0)).mp
        (he.symm.trans (by decide +kernel))⟩))
    · exact .inr (.inr (.inr ⟨rfl,(Nat.pow_left_inj (by decide : 2 ≠ 0)).mp
        (he.symm.trans (by decide +kernel))⟩))
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide +kernel

theorem square_table (m : ℕ) (r : ℤ) (hl : 1 ≤ m) (hu : m ≤ 10000) :
    gap (3/2) m = r^2 ↔ (m = 1 ∧ r.natAbs = 1) ∨ (m = 2 ∧ r.natAbs = 1) ∨
      (m = 4 ∧ r.natAbs = 0) ∨ (m = 23 ∧ r.natAbs = 129) := by
  rw [← nat_table m r.natAbs hl hu,gap_delta,← Nat.cast_inj (R := ℤ),
    Nat.cast_pow,Int.natCast_natAbs,sq_abs]

theorem full_rows (m r : ℕ) (hl : 1 ≤ m) (hu : m ≤ 10000) :
    gap (3/2) m = (r : ℤ)^2 ↔
    let row := (m,⌊((3:ℝ)/2)^m⌋,⌊((3:ℝ)/2)^(2*m)⌋,r)
    row = (1,1,2,1) ∨ row = (2,2,5,1) ∨ row = (4,5,25,0) ∨ row = (23,11222,125949925,129) := by
  rw [square_table m r hl hu]
  simp only [Int.natAbs_natCast,value_floor]
  constructor
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide +kernel
  · simp only [Prod.mk.injEq];tauto

end RPH.FiniteSquares
