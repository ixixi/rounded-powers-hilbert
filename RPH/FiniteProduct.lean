module

public import RPH.Product
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section


/-! The explicit factors underlying the 54 finite tests. Adjacent swaps
connect the blocks and a shift of one on the end edge generates every
label difference, even for a one-element label set. -/
open Equiv RPH.Product
namespace RPH.FiniteProduct
variable {d n : ℕ} [NeZero n]

def adjacent (i j : Fin (d+1)) : Prop := i.val + 1 = j.val

theorem connected (d : ℕ) : Connected (adjacent (d := d)) := by
  let E (i j : Fin (d+1)) := adjacent i j ∨ adjacent j i
  have fromZero (i : Fin (d+1)) : Relation.ReflTransGen E 0 i := by
    induction i using Fin.induction with
    | zero => exact .refl
    | succ k ih => exact .tail ih (.inl rfl)
  have toZero (i : Fin (d+1)) : Relation.ReflTransGen E i 0 := by
    induction i using Fin.induction with
    | zero => exact .refl
    | succ k ih => exact .head (show E k.succ k.castSucc from .inr rfl) ih
  exact fun i j => (toZero i).trans (fromZero j)

def model (d n : ℕ) := monodromy adjacent (0 : Fin (d+1)) (Fin.last d) (1 : ZMod n)

theorem endpoints (hd : 0 < d) : (0 : Fin (d+1)) ≠ Fin.last d :=
  fun h => hd.ne (congrArg Fin.val h)

theorem transitive (hd : 0 < d) : SheetTransitive (model d n) := by
  rintro ⟨i,x⟩ ⟨j,y⟩
  have hxy : y-x ∈ AddSubgroup.zmultiples (1 : ZMod n) := by
    rw [AddSubgroup.mem_zmultiples_iff]
    refine ⟨(y-x).val,?_⟩
    simp
  have hs : shift (transfer 0 (Fin.last d) (y-x)) ∈ model d n :=
    multiple_translation _ (edge_translation (connected d)) hxy
  have hb (i : Fin (d+1)) : block (ZMod n) (swap 0 i) ∈ model d n := pure_mem (connected d) _
  refine ⟨_,(model d n).mul_mem (hb j) ((model d n).mul_mem hs (hb i)),?_⟩
  simp [transfer,endpoints hd]

def complete (a : Fin d → ZMod n) : Fin (d+1) → ZMod n :=
  Fin.cons (-(∑ i, a i)) a

omit [NeZero n] in
theorem complete_sum (a : Fin d → ZMod n) : ∑ i, complete a i = 0 := by
  rw [Fin.sum_univ_succ]
  simp [complete]

omit [NeZero n] in
theorem complete_recover {a : Fin (d+1) → ZMod n} (ha : ∑ i, a i = 0) :
    complete (fun i => a i.succ) = a := by
  rw [Fin.sum_univ_succ,add_eq_zero_iff_eq_neg] at ha
  funext i
  cases i using Fin.cases with
  | zero => simp [complete,ha]
  | succ i => simp [complete]

def form (hd : 0 < d) (z : Perm (Fin (d+1)) × (Fin d → ZMod n)) : model d n :=
  ⟨block (ZMod n) z.1 * shift (complete z.2),
    (monodromy_iff (connected d) (endpoints hd) (transitive hd) _).mpr
      ⟨z.1,_,complete_sum z.2,rfl⟩⟩

theorem bijective (hd : 0 < d) : Function.Bijective (form (n:=n) hd) := by
  constructor
  · rintro ⟨σ,a⟩ ⟨τ,b⟩ he
    have hh (i : Fin (d+1)) : (σ i,complete a i) = (τ i,complete b i) := by
      have h := DFunLike.congr_fun (congrArg Subtype.val he) (i,0)
      simpa [form] using h
    exact Prod.ext (Perm.ext (fun i => congrArg Prod.fst (hh i)))
      (funext fun i => by simpa [complete] using congrArg Prod.snd (hh i.succ))
  · rintro ⟨g,hg⟩
    obtain ⟨σ,a,ha,rfl⟩ := (monodromy_iff (connected d) (endpoints hd)
      (transitive (n:=n) hd) g).mp hg
    refine ⟨(σ,fun i => a i.succ),Subtype.ext ?_⟩
    simp [form,complete_recover ha]

theorem order (n : ℕ) [NeZero n] (hd : 0 < d) :
    Nat.card (model d n) = (d+1).factorial * n^d := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (bijective (n:=n) hd)),Nat.card_eq_fintype_card]
  simp [Fintype.card_perm,ZMod.card]

theorem checks :
    Fintype.card (Fin 6 × Fin 9) = 54 ∧
    ∀ i : Fin 6, ∀ j : Fin 9,
      Nat.card (model (i.val+1) (j.val+1)) =
        (i.val+2).factorial * (j.val+1)^(i.val+1) := by
  exact ⟨by simp,fun i j => order (j.val+1) (Nat.succ_pos _)⟩

end RPH.FiniteProduct
