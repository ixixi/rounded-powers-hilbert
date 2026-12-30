module

public import RPH.Laurent
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section


/-! Submodularity and averaging for a transitive family of coefficient
spaces. The action need only preserve the rank function. -/
noncomputable section
open scoped Classical Pointwise
open Finset
namespace RPH.Sparse

variable {I : Type} {p : ℕ} (V : I → Submodule ℂ (Fin p → ℂ))

def rI (S : Finset I) : ℕ := Module.finrank ℂ ↥(⨆ i ∈ S, V i)

theorem rI_le (S : Finset I) : rI V S ≤ p := by
  simpa [rI,Module.finrank_pi] using (⨆ i ∈ S, V i).finrank_le

theorem rI_empty : rI V ∅ = 0 := by simp [rI]

theorem rI_full (S : Finset I) (h : (⨆ i ∈ S, V i) = ⊤) : rI V S = p := by
  rw [rI,h]
  simp

theorem rank_spaces_mono {S T : Finset I} (h : S ⊆ T) :
    (⨆ i ∈ S, V i) ≤ ⨆ i ∈ T, V i :=
  iSup₂_le fun i hi => le_iSup₂_of_le i (h hi) le_rfl

theorem rI_mono {S T : Finset I} (h : S ⊆ T) : rI V S ≤ rI V T :=
  Submodule.finrank_mono (rank_spaces_mono V h)

variable [DecidableEq I]

/-- Adding a new space contributes less dimension to a larger sum. -/
theorem rI_increment {S T : Finset I} (h : S ⊆ T) (a : I) :
    rI V (insert a T) + rI V S ≤ rI V (insert a S) + rI V T := by
  have h₁ := (V a).finrank_sup_add_finrank_inf_eq (⨆ i ∈ S, V i)
  have h₂ := (V a).finrank_sup_add_finrank_inf_eq (⨆ i ∈ T, V i)
  have h₃ := Submodule.finrank_mono
    (inf_le_inf (le_refl (V a)) (rank_spaces_mono V h))
  unfold rI
  rw [Finset.iSup_insert,Finset.iSup_insert]
  omega

/-- A choice of successive increments on the whole set gives lower
bounds on the ranks of all its subsets simultaneously. -/
theorem rank_weights (S : Finset I) :
    ∃ w : I → ℕ, (∑ i ∈ S, w i) = rI V S ∧
      ∀ T ⊆ S, (∑ i ∈ T, w i) ≤ rI V T := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp [rI_empty],fun _ _ => by simp⟩
  | @insert a S ha ih =>
    obtain ⟨w,hw,hw'⟩ := ih
    let d := rI V (insert a S) - rI V S
    refine ⟨Function.update w a d,?_,?_⟩
    · rw [Finset.sum_insert ha, Function.update_self, Finset.sum_update_of_notMem ha, hw]
      exact Nat.sub_add_cancel (rI_mono V (subset_insert a S))
    intro T ht
    have he := Finset.subset_insert_iff.mp ht
    by_cases h : a ∈ T
    · rw [← Finset.sum_erase_add _ _ h, Finset.sum_update_of_notMem (notMem_erase _ _),
        Function.update_self]
      have hu := hw' _ he
      have hv := rI_increment V he a
      rw [insert_erase h] at hv
      have hm := rI_mono V (subset_insert a S)
      unfold d
      omega
    · rw [Finset.sum_update_of_notMem h]
      rw [erase_eq_of_notMem h] at he
      exact hw' _ he

variable [Fintype I] (G : Type) [Group G] [Fintype G] [MulAction G I]
    [MulAction.IsPretransitive G I]

omit [DecidableEq I] [Fintype I] in
theorem orbit_sum_constant (w : I → ℕ) (i j : I) :
    ∑ g : G, w (g • i) = ∑ g : G, w (g • j) := by
  obtain ⟨a,rfl⟩ := MulAction.exists_smul_eq G i j
  simp_rw [← mul_smul]
  exact (Equiv.sum_comp (Equiv.mulRight a) (fun g : G => w (g • i))).symm

/-- Averaging uses only natural numbers and counts each translate with
its multiplicity in the group. -/
theorem rank_average
    (hinv : ∀ g : G, ∀ S : Finset I, rI V (g • S) = rI V S) (S : Finset I) :
    S.card * rI V univ ≤ Fintype.card I * rI V S := by
  by_cases h : Nonempty I
  · obtain ⟨a⟩ := h
    obtain ⟨w,hw,hw'⟩ := rank_weights V univ
    let c := ∑ g : G, w (g • a)
    have he (T : Finset I) :
        T.card * c = ∑ g : G, ∑ i ∈ T, w (g • i) := by
      rw [Finset.sum_comm]
      simp_rw [fun i => orbit_sum_constant G w i a]
      simp [c]
    have hc : Fintype.card I * c = Fintype.card G * rI V univ := by
      rw [← card_univ,he]
      have hg (g : G) : ∑ i, w (g • i) = rI V univ :=
        (Equiv.sum_comp (MulAction.toPerm g) w).trans hw
      simp [hg]
    have ht : S.card * c ≤ Fintype.card G * rI V S := by
      rw [he]
      have hg (g : G) : ∑ i ∈ S, w (g • i) ≤ rI V S := by
        have hl := hw' (g • S) (subset_univ _)
        rw [hinv,Finset.smul_finset_def,Finset.sum_image (show Function.Injective (fun i : I => g • i) from
          (MulAction.toPerm g).injective).injOn] at hl
        exact hl
      simpa using Finset.sum_le_sum (s := univ) (fun g _ => hg g)
    apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := G))
    calc
      Fintype.card G * (S.card * rI V univ) = S.card * (Fintype.card G * rI V univ) :=
        mul_left_comm _ _ _
      _ = Fintype.card I * (S.card * c) := by rw [← hc,mul_left_comm]
      _ ≤ Fintype.card I * (Fintype.card G * rI V S) := Nat.mul_le_mul_left _ ht
      _ = _ := mul_left_comm _ _ _
  · let := not_nonempty_iff.mp h
    simp [rI_empty]

/-- Strict deficiency bound for every proper subset (D1). -/
theorem D1 (hf : rI V univ = p) (hp : p < Fintype.card I)
    (hinv : ∀ g : G, ∀ S : Finset I, rI V (g • S) = rI V S)
    (S : Finset I) (hs : S ≠ univ) : S.card + p < Fintype.card I + rI V S := by
  have h := rank_average V G hinv S
  rw [hf] at h
  have hin := (Finset.card_lt_iff_ne_univ S).mpr hs
  by_contra! hc
  have hl := Nat.mul_le_mul_left (Fintype.card I) hc
  zify at h hp hin hl
  nlinarith [mul_pos (sub_pos.mpr hp) (sub_pos.mpr hin)]

end RPH.Sparse
