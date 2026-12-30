module

public import RPH.LabelTransportMap

@[expose] public section

/-! A two-block involution determines its own crossing bijection.
A permutation fixing the complement of one block is a local loop. -/
noncomputable section
open Equiv RPH.Product
open scoped Classical
namespace RPH.LabelTransport

variable {I A : Type*} [DecidableEq I]

structure Interchange (i j : I) (p : Perm (I × A)) : Prop where
  over : ∀ k x, (p (k,x)).1 = swap i j k
  outside : ∀ k, k ≠ i → k ≠ j → ∀ x, p (k,x) = (k,x)
  square : ∀ z, p (p z) = z

def Supported (i : I) (p : Perm (I × A)) : Prop :=
  ∀ k, k ≠ i → ∀ x, p (k,x) = (k,x)

variable {i j : I} {p : Perm (I × A)}

theorem Interchange.first (h : Interchange i j p) (a : A) :
    p (i,a) = (j,(p (i,a)).2) := Prod.ext ((h.over _ _).trans (swap_apply_left _ _)) rfl

theorem Interchange.second (h : Interchange i j p) (a : A) :
    p (j,a) = (i,(p (j,a)).2) := Prod.ext ((h.over _ _).trans (swap_apply_right _ _)) rfl

def Interchange.bijection (h : Interchange i j p) : Perm A where
  toFun x := (p (i,x)).2
  invFun x := (p (j,x)).2
  left_inv x := by dsimp only; rw [← h.first x,h.square]
  right_inv x := by dsimp only; rw [← h.second x,h.square]

theorem Interchange.as_cross (h : Interchange i j p) (hne : i ≠ j) :
    p = cross i j h.bijection := by
  apply Perm.ext
  rintro ⟨k,x⟩
  by_cases hi : k = i
  · subst k
    rw [cross_first hne]
    exact h.first _
  by_cases hj : k = j
  · subst k
    rw [cross_second hne]
    exact h.second _
  rw [h.outside _ hi hj,cross_other hi hj]

omit [DecidableEq I] in
theorem Supported.over (h : Supported i p) (x : A) : p (i,x) = (i,(p (i,x)).2) := by
  have he : (p (i,x)).1 = i := by
    by_contra hn
    have hf : p (p (i,x)) = p (i,x) := h _ hn _
    exact hn (congrArg Prod.fst (p.injective hf))
  exact Prod.ext he rfl

omit [DecidableEq I] in
theorem Supported.inverse (h : Supported i p) : Supported i p.symm := by
  intro k hk x
  apply p.injective
  rw [p.apply_symm_apply,h _ hk]

def Supported.bijection (h : Supported i p) : Perm A where
  toFun x := (p (i,x)).2
  invFun x := (p.symm (i,x)).2
  left_inv x := by dsimp only; rw [← h.over x,p.symm_apply_apply]
  right_inv x := by dsimp only; rw [← h.inverse.over x,p.apply_symm_apply]

theorem Supported.as_loop (h : Supported i p) : p = onBlock i h.bijection := by
  apply Perm.ext
  rintro ⟨k,x⟩
  rw [onBlock_apply]
  by_cases hk : k = i
  · subst k
    rw [ite_eq_left rfl]
    exact h.over _
  rw [ite_eq_right hk,h _ hk]

end RPH.LabelTransport
