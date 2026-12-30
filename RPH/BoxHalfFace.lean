module

public import RPH.BoxHalfVolume

@[expose] public section


/-! §6.2. Count a signed strip by fixing every coordinate except the indicated one. -/
noncomputable section
open RPH.Laurent RPH.Box
open scoped Classical
namespace RPH.BoxHalf
variable {s n l L B q : ℕ}

/-- The signed interval has length exactly q, even before B has reached q. -/
def band (l L B q : ℕ) (i : Face s) : Finset (Exponent s l) :=
  (region s l L B).filter fun x => (B : ℤ) - q < forms L i x

/-- Keep all affine coordinates and all torus coordinates other than j. -/
def others (j : Fin (n+1)) (x : Exponent (n+1) l) : (Fin n → ℤ) × (Fin l → ℕ) :=
  (tor x ∘ j.succAbove, aff x)

theorem others_mem (j : Fin (n+1)) {x : Exponent (n+1) l} (hx : x ∈ region (n+1) l L B) :
    others j x ∈ (ints n B) ×ˢ (nats l B) := by
  obtain ⟨hu,hI⟩ := coordinates hx
  exact Finset.mem_product.mpr ⟨(mem_ints _ _).mpr fun k =>
    (mem_ints _ _).mp hu (j.succAbove k), hI⟩

theorem determined (i : Face (n+1)) {x y : Exponent (n+1) l}
    (ho : others i.1 x = others i.1 y) (hf : forms L i x = forms L i y) : x = y := by
  rcases i with ⟨j,b⟩
  have hi : aff x = aff y := by
    have h := congrArg Prod.snd ho
    exact h
  apply Box.ext _ hi
  funext k
  by_cases h : k = j
  · subst k
    rw [form_eq, form_eq, hi] at hf
    split at hf <;> omega
  · obtain ⟨t,rfl⟩ := Fin.exists_succAbove_eq h
    exact congrFun (congrArg Prod.fst ho) t

/-- In a fixed fiber, the signed form distinguishes the remaining coordinate. -/
theorem fixed_card (hL : 0 < L) (i : Face (n+1)) (w : (Fin n → ℤ) × (Fin l → ℕ)) :
    ((band l L B q i).filter fun x => others i.1 x = w).card ≤ q := by
  have hh : (Finset.Ioc ((B : ℤ) - q) B).card = q := by rw [Int.card_Ioc]; omega
  refine le_trans (Finset.card_le_card_of_injOn (fun x => forms L i x) ?_ ?_) hh.le
  · intro x hx
    obtain ⟨hx',h⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hx).1
    exact Finset.mem_Ioc.mpr ⟨h, (region_eq hL (Nat.succ_pos n) x).mp hx' i⟩
  · intro x hx y hy h
    exact determined i ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) h

theorem card_band (hL : 0 < L) (i : Face s) (l B q : ℕ) :
    (band l L B q i).card ≤ q * (2*B+1)^(s+l-1) := by
  cases s with
  | zero => exact Fin.elim0 i.1
  | succ n =>
    have h : Set.MapsTo (others (l := l) i.1) ↑(band l L B q i) ↑((ints n B) ×ˢ (nats l B)) :=
      fun _ hx => others_mem _ (Finset.mem_filter.mp hx).1
    rw [Finset.card_eq_sum_card_fiberwise h, show n+1+l-1=n+l by omega]
    calc
      _ ≤ ∑ _w ∈ (ints n B) ×ˢ (nats l B), q :=
        Finset.sum_le_sum fun w _ => fixed_card hL i w
      _ = q * ((ints n B) ×ˢ (nats l B)).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (box_upper n l B)

end RPH.BoxHalf
