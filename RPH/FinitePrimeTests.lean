module

public import RPH.FinitePrimeSound
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section


/-! The first primes selected by the checker and the implications for
all roots in every extension of the prime field. -/
open RPH.FinitePrimeKernel RPH.FinitePrimeSound
noncomputable section
namespace RPH.FinitePrimeTests
variable {p : ℕ} {L : Type} [Field L]

set_option maxRecDepth 8192 in
theorem primes_eq : primes = (List.range 300).filter (fun n => decide (Nat.Prime n)) := by
  decide +kernel

theorem first {m n : ℕ} (h : cert m n = some p) :
    Nat.Prime p ∧ witness (coeffs m) p n = true ∧ p < 300 ∧
    ∀ q, q < p → Nat.Prime q → witness (coeffs m) q n = false := by
  rw [cert,primes_eq,List.find?_filter,List.find?_range_eq_some] at h
  simp at h
  exact ⟨h.1.1,h.1.2,h.2.1,fun q hq hq' => (h.2.2 q hq).resolve_left (not_not.mpr hq')⟩

theorem check_eq {v : V} (h : (v == x) = true) : v = x := by
  cases v with
  | mk a b c d e =>
    change ((a == 0) && ((b == 1) && ((c == 0) && ((d == 0) && (e == 0))))) = true at h
    simp at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩
    rfl

theorem all_linear (f : V) (k : ℕ)
    (h : (Nat.rec true (fun t a => !linear p f t && a) k) = true) :
    ∀ t, t < k → linear p f t = false := by
  induction k with
  | zero => simp
  | succ k ih =>
    change (!linear p f k && Nat.rec true (fun t a => !linear p f t && a) k) = true at h
    rw [Bool.and_eq_true,Bool.not_eq_eq_eq_not] at h
    intro t ht
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl|hlt
    · exact h.1
    · exact ih h.2 t hlt

theorem no_fixed [CharP L p] [Fact (Nat.Prime p)]
    {f : V} (hn : ∀ t, t < p → linear p f t = false)
    {z : L} (hz : z^5 + val f z = 0) : z^p ≠ z := by
  intro h
  have hb := (Subfield.mem_bot_iff_pow_eq_self L p).mpr h
  rw [← ZMod.fieldRange_castHom_eq_bot p] at hb
  obtain ⟨a,rfl⟩ := hb
  rw [← ZMod.natCast_zmod_val a,map_natCast] at hz
  have ht := hn a.val a.val_lt
  have he : linear p f a.val = true := by
    rw [linear,beq_iff_eq,← Nat.dvd_iff_mod_eq_zero,← CharP.cast_eq_zero_iff L p]
    push_cast
    rw [← hz]
    simp only [val]
    ring
  simp [ht] at he

theorem witness_ok [CharP L p] [Fact (Nat.Prime p)] {g : V} {n : ℕ}
    (hc : p < 300) (hw : witness g p n = true)
    {z : L} (hz : z^5 + val g z = 0) : z^p ≠ z ∧ z^(p^n) = z := by
  unfold witness at hw
  dsimp only at hw
  rw [Bool.and_eq_true] at hw
  rw [← val_res _ z p] at hz
  refine ⟨no_fixed (all_linear _ _ hw.1) hz,?_⟩
  rw [← iterate_ok hc (res_bounded _ (Fact.out : Nat.Prime p).pos) hz n,check_eq hw.2]
  simp [x,val]

end RPH.FinitePrimeTests
