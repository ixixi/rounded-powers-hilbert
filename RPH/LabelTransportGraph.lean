module

public import RPH.LabelTransportMap

@[expose] public section

/-! Connectivity downstairs follows from transitivity upstairs. -/
noncomputable section
open Equiv RPH.Product Relation
open scoped Classical
namespace RPH.LabelTransport

variable {I J A : Type*} [DecidableEq I]
variable (u v : J → I) (σ : J → Perm A)

def moves : Set (Perm (I × A)) := {g | ∃ e, g = cross (u e) (v e) (σ e)}

def loops (L : I → Perm A → Prop) : Set (Perm (I × A)) :=
  {g | ∃ i p, L i p ∧ g = onBlock i p}

def group (L : I → Perm A → Prop) : Subgroup (Perm (I × A)) :=
  Subgroup.closure (moves u v σ ∪ loops L)

def edgeGroup : Subgroup (Perm (I × A)) := Subgroup.closure (moves u v σ)

omit [DecidableEq I] in
theorem path_reverse (s : Finset J) {x y : I} (h : path u v s x y) : path u v s y x := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact ReflTransGen.head he.symm ih

variable [Fintype J]

theorem reach {L : I → Perm A → Prop} {g : Perm (I × A)} (hg : g ∈ group u v σ L) :
    ∀ z, path u v Finset.univ z.1 (g z).1 := by
  change g ∈ Subgroup.closure _ at hg
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    rintro ⟨k,t⟩
    rcases hg with ⟨e,rfl⟩ | ⟨i,p,_,rfl⟩
    · change path u v Finset.univ k (swap (u e) (v e) k)
      by_cases hi : k = u e
      · subst k
        rw [swap_apply_left]
        exact .single (.inl ⟨e,Finset.mem_univ _,rfl,rfl⟩)
      by_cases hj : k = v e
      · subst k
        rw [swap_apply_right]
        exact .single (.inr ⟨e,Finset.mem_univ _,rfl,rfl⟩)
      rw [swap_apply_of_ne_of_ne hi hj]
      exact .refl
    · exact .refl
  | one => exact fun _ => .refl
  | mul g h _ _ hg hh => exact fun z => (hh z).trans (hg (h z))
  | inv g _ hg =>
    intro z
    have he := path_reverse u v _ (hg (g⁻¹ z))
    rw [show g (g⁻¹ z) = z from g.apply_symm_apply _] at he
    exact he

theorem connected [Nonempty A] (L : I → Perm A → Prop)
    (T : SheetTransitive (group u v σ L)) : Connected (edges u v Finset.univ) := by
  intro x y
  let a := Classical.arbitrary A
  obtain ⟨g,hg,he⟩ := T (x,a) (y,a)
  have h := reach u v σ hg (x,a)
  rw [he] at h
  exact h

theorem connected_edges [Nonempty A] (T : SheetTransitive (edgeGroup u v σ)) :
    Connected (edges u v Finset.univ) := by
  apply connected u v σ (fun _ _ => False)
  simpa only [edgeGroup,group,show loops (fun _ _ => False : I → Perm A → Prop) = ∅ from
    Set.eq_empty_of_forall_notMem (by rintro g ⟨_,_,h,_⟩; exact h),Set.union_empty] using T

end RPH.LabelTransport
