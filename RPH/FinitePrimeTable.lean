module

public import RPH.FinitePrimeTests
public import RPH.FinitePrimeBlocks

@[expose] public section


/-! Recover the two least witnesses for every index in the closed interval,
including the location of the largest witness. -/
open RPH.FinitePrimeKernel RPH.FinitePrimeTests
namespace RPH.FinitePrimeTable

theorem retrieve {m : ℕ} {rows : List (ℕ × ℕ)} (hs : scan m rows = true)
    (k : ℕ) (hk : k < rows.length) : ∃ p q, validRow (m+k) p q = true := by
  induction rows generalizing m k with
  | nil => simp at hk
  | cons row rows ih =>
    obtain ⟨p,q⟩ := row
    rw [scan,Bool.and_eq_true] at hs
    cases k with
    | zero => exact ⟨p,q,hs.1⟩
    | succ k =>
      rw [List.length_cons,Nat.succ_lt_succ_iff] at hk
      rw [show m+k.succ = m+1+k by omega]
      exact ih hs.2 k hk

theorem received {m : ℕ} (hl : 1 ≤ m) (hu : m ≤ 10000) :
    ∃ p q, validRow m p q = true := by
  let i : Fin 50 := ⟨(m-1)/200, by omega⟩
  obtain ⟨rows,h⟩ := FinitePrimeBlocks.received i
  rw [block,Bool.and_eq_true,beq_iff_eq] at h
  have hk : (m-1)%200 < rows.length := h.1.symm ▸ Nat.mod_lt _ (by decide)
  have eq : 200*i.val+1+(m-1)%200 = m := by dsimp [i]; omega
  exact eq ▸ retrieve h.2 _ hk

def Record (m p q : ℕ) : Prop :=
  (m = 1 → p = 2 ∧ q = 5) ∧ p < 271 ∧ (m = 3841 → q = 271) ∧ (m ≠ 3841 → q < 271)

theorem certificates {m : ℕ} (hl : 1 ≤ m) (hu : m ≤ 10000) :
    ∃ p q, cert m 5 = some p ∧ cert m 6 = some q ∧ Record m p q := by
  obtain ⟨p,q,h⟩ := received hl hu
  simp only [validRow,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hp,hq⟩,h₁⟩,hlt⟩,h₂⟩ := h
  refine ⟨p,q,hp,hq,?_,hlt,?_,?_⟩
  · intro h
    simpa [h] using h₁
  · intro h
    simpa [h] using h₂
  · intro h
    simpa [h] using h₂

theorem maximum : (∃ p, cert 3841 5 = some p ∧ p < 271) ∧ cert 3841 6 = some 271 := by
  obtain ⟨p,q,hp,hq,_,hlt,h,_⟩ := certificates (m := 3841) (by decide) (by decide)
  exact ⟨⟨p,hp,hlt⟩, h rfl ▸ hq⟩

end RPH.FinitePrimeTable
