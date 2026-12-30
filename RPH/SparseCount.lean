module

public import RPH.SparseVisits

@[expose] public section


/-! The row count for consecutive positive exponents. -/
noncomputable section
open scoped Classical
namespace RPH.Sparse

theorem consecutive_count {h : ℕ} (hh : 0 < h) (k c : ℕ) :
    Fintype.card (survivingRows (fun i : Fin k => i.val+1) h c) = k * h.gcd c / h := by
  let g := h.gcd c
  have hg : 0 < g := Nat.gcd_pos_of_pos_left c hh
  let I := survivingRows (fun i : Fin k => i.val+1) h c
  have hd (i : I) : h ∣ (i.val.val+1) * g := Nat.dvd_mul_gcd_iff_dvd_mul.mpr i.property
  have hp (i : I) : 0 < (i.val.val+1) * g / h :=
    Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos (Nat.succ_pos _) hg) (hd i)) hh
  let f (i : I) : Fin (k*g/h) :=
    ⟨(i.val.val+1)*g/h-1, by
      have hle := Nat.div_le_div_right (Nat.mul_le_mul_right g
        (show i.val.val+1 ≤ k from i.val.isLt)) (c := h)
      have := hp i
      omega⟩
  have hi : Function.Injective f := by
    intro i j e
    have he : (i.val.val+1)*g/h-1 = (j.val.val+1)*g/h-1 := congrArg Fin.val e
    have hq : (i.val.val+1)*g/h = (j.val.val+1)*g/h := by have := hp i; have := hp j; omega
    have e' := congrArg (· * h) hq
    rw [Nat.div_mul_cancel (hd i),Nat.div_mul_cancel (hd j)] at e'
    exact Subtype.ext (Fin.ext (Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hg e')))
  have hs : Function.Surjective f := by
    intro j
    have h₁ : (j.val+1)*h ≤ k*g := (Nat.le_div_iff_mul_le hh).mp j.isLt
    obtain ⟨a,ha⟩ := dvd_mul_of_dvd_right (Nat.gcd_dvd_left h c) (j.val+1)
    have e : (j.val+1)*h = a*g := ha.trans (mul_comm _ _)
    have h₂ : a ≤ k := (Nat.mul_le_mul_right_iff hg).mp (e ▸ h₁)
    have h₃ : 0 < a := Nat.pos_of_mul_pos_right (e ▸ Nat.mul_pos (Nat.succ_pos j.val) hh)
    let i : I := ⟨⟨a-1,by omega⟩,Nat.dvd_mul_gcd_iff_dvd_mul.mp (by
      change h ∣ (a-1+1)*g
      rw [Nat.sub_add_cancel h₃,←e]
      exact dvd_mul_left _ _)⟩
    refine ⟨i,Fin.ext ?_⟩
    change (a-1+1)*g/h-1 = j.val
    rw [Nat.sub_add_cancel h₃,←e,Nat.mul_div_cancel _ hh,Nat.add_sub_cancel]
  exact (Fintype.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)).trans (Fintype.card_fin _)

end RPH.Sparse
