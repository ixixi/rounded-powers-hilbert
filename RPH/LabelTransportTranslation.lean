module

public import RPH.LabelTransportGraph
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-! Commuting with the deck translations forces a crossing to act by
opposite shifts. A change of origins preserves the total shift. -/
noncomputable section
open Equiv RPH.Product
open scoped Classical
namespace RPH.LabelTransport

variable {I A : Type*} [AddCommGroup A]

def translations (A : Type*) [AddCommGroup A] : Subgroup (Perm A) where
  carrier := {p | ∀ t a, p (t+a) = p t + a}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro p q hp hq t a
    rw [Perm.mul_apply,Perm.mul_apply,hq t a,hp]
  inv_mem' := by
    intro p hp t a
    apply p.injective
    rw [hp,show p (p⁻¹ (t+a)) = t+a from p.apply_symm_apply _,
      show p (p⁻¹ t) = t from p.apply_symm_apply _]

theorem translated {p : Perm A} (hp : p ∈ translations A) (a : A) :
    p a = a + p 0 := by
  have h := hp 0 a
  simpa [add_comm] using h

theorem inverse_translated {p : Perm A} (hp : p ∈ translations A) (a : A) :
    p.symm a = a - p 0 := by
  apply p.injective
  rw [p.apply_symm_apply,translated hp,sub_add_cancel]

/-- Commuting with a single cyclic generator suffices, also for N = 1. -/
theorem cyclic_translation {N : ℕ} [NeZero N] (p : Perm (ZMod N))
    (h : ∀ t, p (t+1) = p t + 1) : p ∈ translations (ZMod N) := by
  intro t a
  obtain ⟨n,rfl⟩ := ZMod.natCast_zmod_surjective a
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ,← add_assoc,h,ih,add_assoc]

theorem opposite [DecidableEq I] {i j : I} (hne : i ≠ j) {p : Perm A}
    (hp : p ∈ translations A) :
    cross i j p = block A (swap i j) * shift (transfer i j (p 0)) := by
  apply Perm.ext
  rintro ⟨k,x⟩
  by_cases hi : k = i
  · subst k
    rw [cross_first hne,translated hp]
    simp [transfer,hne]
  by_cases hj : k = j
  · subst k
    rw [cross_second hne,show p⁻¹ x = x - p 0 from inverse_translated hp x]
    simp [transfer,hne.symm,sub_eq_add_neg]
  rw [cross_other hi hj]
  simp [transfer,hi,hj,swap_apply_of_ne_of_ne hi hj]

variable [Fintype I]

def balanced (g : Perm (I × A)) : Prop :=
  ∃ (π : Perm I) (a : I → A), (∑ k, a k) = 0 ∧ g = block A π * shift a

theorem balance_forward (B : I → Perm A) (hB : ∀ i, B i ∈ translations A)
    {g : Perm (I × A)} (hg : balanced g) : balanced ((charts B).permCongr g) := by
  obtain ⟨π,a,ha,rfl⟩ := hg
  let t (i) := B i 0
  refine ⟨π,fun i => a i + t (π i) - t i,?_,?_⟩
  · rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Equiv.sum_comp π t,ha,
      zero_add,sub_self]
  · apply Perm.ext
    rintro ⟨k,x⟩
    simp only [permCongr_apply,charts_symm_apply,Perm.mul_apply,shift_apply,block_apply,
      charts_apply,t]
    rw [inverse_translated (hB k),translated (hB (π k))]
    congr 1
    abel

theorem balance_iff (B : I → Perm A) (hB : ∀ i, B i ∈ translations A)
    (g : Perm (I × A)) : balanced ((charts B).permCongr g) ↔ balanced g := by
  refine ⟨fun h => ?_,balance_forward B hB⟩
  have he : charts (fun i => (B i)⁻¹) = (charts B).symm := rfl
  have hh := balance_forward (fun i => (B i)⁻¹)
    (fun i => (translations A).inv_mem (hB i)) h
  rw [he,← permCongr_symm,symm_apply_apply] at hh
  exact hh

theorem sum_transport (B : I → Perm A) (hB : ∀ i, B i ∈ translations A)
    (π : Perm I) (x : I → A) (b : A) (hx : ∑ i, x i = b) :
    (∑ i, B (π i) (x i)) = b + ∑ i, B i 0 := by
  have he (i) := translated (hB (π i)) (x i)
  simp_rw [he]
  rw [Finset.sum_add_distrib,hx,Equiv.sum_comp π (fun i => B i 0)]

end RPH.LabelTransport
