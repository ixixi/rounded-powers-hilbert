module

public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.Perm.ClosureSwap
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Tactic.Abel

@[expose] public section


/-! Permutations of labelled sheets after trivialising the tree edges.
The geometric assertion that branch loops have these forms is separate. -/
namespace RPH.Product

open Equiv

variable {I A : Type*}

/-- Pure change of block, leaving the label alone. -/
def block (A : Type*) : Perm I →* Perm (I × A) where
  toFun σ := σ.prodCongr (Equiv.refl A)
  map_one' := by ext <;> rfl
  map_mul' _ _ := by ext <;> rfl

@[simp] theorem block_apply (σ : Perm I) (i : I) (a : A) :
    block A σ (i,a) = (σ i,a) := rfl

/-- Connectivity of the unoriented graph of pure edges. -/
def Connected (E : I → I → Prop) : Prop :=
  ∀ i j, Relation.ReflTransGen (fun x y => E x y ∨ E y x) i j


theorem all_blocks [DecidableEq I] [Finite I] {E : I → I → Prop}
    (C : Connected E) (G : Subgroup (Perm (I × A)))
    (edges : ∀ i j, E i j → block A (swap i j) ∈ G) (σ : Perm I) :
    block A σ ∈ G := by
  let B := G.comap (block A)
  have h : ∀ i j, swap i j ∈ B := by
    intro i j
    induction C i j with
    | refl => rw [swap_self]; exact B.one_mem
    | @tail u v _ he ih =>
      refine SubmonoidClass.swap_mem_trans B ih ?_
      rcases he with h | h
      · exact edges u v h
      · rw [swap_comm]; exact edges v u h
  change σ ∈ B
  exact σ.swap_induction_on B.one_mem fun _ i j _ ih => B.mul_mem (h i j) ih

/-- Transitivity on individual sheets. -/
def SheetTransitive (G : Subgroup (Perm (I × A))) : Prop :=
  ∀ x y : I × A, ∃ g ∈ G, g x = y

section Balanced
variable [AddCommGroup A]

def shift (a : I → A) : Perm (I × A) where
  toFun x := (x.1, x.2 + a x.1)
  invFun x := (x.1, x.2 - a x.1)
  left_inv x := by simp
  right_inv x := by simp

@[simp] theorem shift_apply (a : I → A) (i : I) (t : A) :
    shift a (i,t) = (i,t + a i) := rfl

@[simp] theorem shift_zero : shift (0 : I → A) = 1 := by
  apply Perm.ext
  rintro ⟨i,t⟩
  simp

theorem shift_add (a b : I → A) : shift (a + b) = shift b * shift a := by
  apply Perm.ext
  rintro ⟨i,t⟩
  simp [add_assoc]

theorem shift_neg (a : I → A) : shift (-a) = (shift a)⁻¹ := by
  apply Perm.ext
  rintro ⟨i,t⟩
  change (i,t + -(a i)) = (i,t - a i)
  rw [sub_eq_add_neg]

variable [DecidableEq I]

/-- The two labels introduced by a shifted swap cancel exactly. -/
def transfer (i j : I) (h : A) : I → A := Pi.single i h - Pi.single j h

def generators (E : I → I → Prop) (i j : I) (h : A) : Set (Perm (I × A)) :=
  {g | (∃ u v, E u v ∧ g = block A (swap u v)) ∨
        g = block A (swap i j) * shift (transfer i j h)}

def monodromy (E : I → I → Prop) (i j : I) (h : A) :=
  Subgroup.closure (generators E i j h)

variable {E : I → I → Prop} {i j : I} {h : A}

theorem pure_mem [Finite I] (C : Connected E) (σ : Perm I) :
    block A σ ∈ monodromy E i j h :=
  all_blocks C _ (fun u v huv => Subgroup.subset_closure (.inl ⟨u,v,huv,rfl⟩)) σ

theorem edge_translation [Finite I] (C : Connected E) :
    shift (transfer i j h) ∈ monodromy E i j h := by
  rw [← (monodromy E i j h).mul_mem_cancel_left (pure_mem C (swap i j))]
  exact Subgroup.subset_closure (.inr rfl)

/-- Normal form, including the label congruence and the zero-sum invariant. -/
theorem normal_form [Fintype I] {g : Perm (I × A)}
    (hg : g ∈ monodromy E i j h) :
    ∃ (σ : Perm I) (a : I → A), (∑ k, a k) = 0 ∧
      (∀ k, a k ∈ AddSubgroup.zmultiples h) ∧
      ∀ k x, g (k,x) = (σ k, x + a k) := by
  change g ∈ Subgroup.closure (generators E i j h) at hg
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with ⟨u,v,_,rfl⟩ | rfl
    · exact ⟨swap u v, 0, by simp, fun k => (AddSubgroup.zmultiples h).zero_mem, by simp⟩
    · refine ⟨swap i j, transfer i j h, ?_, ?_, by simp⟩
      · simp [transfer, Finset.sum_sub_distrib, Pi.single_apply]
      · intro k
        apply (AddSubgroup.zmultiples h).sub_mem <;>
          simp only [Pi.single_apply] <;> split <;>
          first | exact AddSubgroup.mem_zmultiples h | exact (AddSubgroup.zmultiples h).zero_mem
  | one => exact ⟨1, 0, by simp, fun k => (AddSubgroup.zmultiples h).zero_mem, by simp⟩
  | mul f g _ _ hf hg =>
    obtain ⟨σ,a,sa,ca,fa⟩ := hf
    obtain ⟨τ,b,sb,cb,gb⟩ := hg
    refine ⟨σ * τ, fun k => b k + a (τ k), ?_,
      fun k => (AddSubgroup.zmultiples h).add_mem (cb k) (ca (τ k)), ?_⟩
    · rw [Finset.sum_add_distrib, Equiv.sum_comp τ a, sa, sb, zero_add]
    · intro k x
      rw [Perm.mul_apply, gb, fa, Perm.mul_apply, add_assoc]
  | inv g _ hg =>
    obtain ⟨σ,a,sa,ca,ga⟩ := hg
    refine ⟨σ⁻¹, fun k => -a (σ⁻¹ k), ?_,
      fun k => (AddSubgroup.zmultiples h).neg_mem (ca _), ?_⟩
    · rw [Finset.sum_neg_distrib, Equiv.sum_comp σ⁻¹ a, sa, neg_zero]
    · intro k x
      apply g.injective
      rw [show g (g⁻¹ (k,x)) = (k,x) from g.apply_symm_apply _, ga]
      simp

theorem edge_generates [Fintype I] (T : SheetTransitive (monodromy E i j h))
    (x : A) : x ∈ AddSubgroup.zmultiples h := by
  obtain ⟨g,hg,eq⟩ := T (i,0) (i,x)
  obtain ⟨σ,a,_,ca,ga⟩ := normal_form hg
  have : a i = x := by simpa [ga] using congrArg Prod.snd eq
  exact this ▸ ca i

/-- Conjugate the extra edge by a pure block permutation. -/
theorem transfer_perm (σ : Perm I) :
    shift (transfer (σ i) (σ j) h) =
      block A σ * shift (transfer i j h) * (block A σ)⁻¹ := by
  rw [← map_inv]
  apply Perm.ext
  rintro ⟨k,t⟩
  simp only [Perm.mul_apply, block_apply, shift_apply]
  obtain ⟨l,rfl⟩ := σ.surjective k
  simp [transfer, Pi.single_apply]

theorem multiple_translation (G : Subgroup (Perm (I × A)))
    (m : shift (transfer i j h) ∈ G) {x : A} (hx : x ∈ AddSubgroup.zmultiples h) :
    shift (transfer i j x) ∈ G := by
  let B : AddSubgroup A :=
    { carrier := {z | shift (transfer i j z) ∈ G}
      zero_mem' := by simp [transfer]
      add_mem' := by
        intro a b ha hb
        have e : transfer i j (a + b) = transfer i j a + transfer i j b := by
          funext k
          simp only [transfer, Pi.sub_apply, Pi.add_apply, Pi.single_apply]
          split_ifs <;> abel
        change shift (transfer i j (a + b)) ∈ G
        rw [e, shift_add]
        exact G.mul_mem hb ha
      neg_mem' := by
        intro a ha
        have e : transfer i j (-a) = -transfer i j a := by
          funext k
          simp only [transfer, Pi.sub_apply, Pi.neg_apply, Pi.single_apply]
          split_ifs <;> abel
        change shift (transfer i j (-a)) ∈ G
        rw [e, shift_neg]
        exact G.inv_mem ha }
  exact (show AddSubgroup.zmultiples h ≤ B from AddSubgroup.zmultiples_le.mpr m) hx

theorem star_translation [Fintype I] (C : Connected E) (hne : i ≠ j)
    (T : SheetTransitive (monodromy E i j h)) (k : I) (x : A) :
    shift (transfer k j x) ∈ monodromy E i j h := by
  by_cases eq : k = j
  · simp [eq, transfer]
  have e : swap i k j = j := swap_apply_of_ne_of_ne hne.symm (Ne.symm eq)
  have hb : block A (swap i k) ∈ monodromy E i j h := pure_mem C _
  have hs : shift (transfer i j x) ∈ monodromy E i j h :=
    multiple_translation _ (edge_translation C) (edge_generates T x)
  have hm := (monodromy E i j h).mul_mem ((monodromy E i j h).mul_mem hb hs)
    ((monodromy E i j h).inv_mem hb)
  rw [← transfer_perm, swap_apply_left, e] at hm
  exact hm

theorem balanced_translation [Fintype I] (C : Connected E) (hne : i ≠ j)
    (T : SheetTransitive (monodromy E i j h)) (a : I → A) (ha : ∑ k, a k = 0) :
    shift a ∈ monodromy E i j h := by
  have hs : ∀ s : Finset I, shift (∑ k ∈ s, transfer k j (a k)) ∈ monodromy E i j h := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      rw [Finset.sum_insert hk, shift_add]
      exact (monodromy E i j h).mul_mem ih (star_translation C hne T k _)
  have dec : ∑ k, transfer k j (a k) = a := by
    funext l
    simp only [Finset.sum_apply, transfer, Pi.sub_apply, Pi.single_apply,
      Finset.sum_sub_distrib, Finset.sum_ite_irrel, ha]
    simp
  simpa only [dec] using hs Finset.univ

/-- Equality with the zero-sum subgroup of the wreath product, in coordinates. -/
theorem monodromy_iff [Fintype I] (C : Connected E) (hne : i ≠ j)
    (T : SheetTransitive (monodromy E i j h)) (g : Perm (I × A)) :
    g ∈ monodromy E i j h ↔
      ∃ (σ : Perm I) (a : I → A), (∑ k, a k) = 0 ∧ g = block A σ * shift a := by
  constructor
  · intro hg
    obtain ⟨σ,a,sa,_,fa⟩ := normal_form hg
    refine ⟨σ,a,sa,Perm.ext ?_⟩
    rintro ⟨k,t⟩
    exact fa k t
  · rintro ⟨σ,a,sa,rfl⟩
    exact (monodromy E i j h).mul_mem (pure_mem C _) (balanced_translation C hne T a sa)

/-- A simultaneous ordering and choice is a list of sheets indexed by the positions
of a permutation. The sum of labels is an arbitrary prescribed value. -/
theorem ordered_transitive [Fintype I] (C : Connected E) (hne : i ≠ j)
    (T : SheetTransitive (monodromy E i j h)) (σ τ : Perm I)
    (x y : I → A) (b : A) (hx : ∑ k, x k = b) (hy : ∑ k, y k = b) :
    ∃ g ∈ monodromy E i j h, ∀ k, g (σ k,x k) = (τ k,y k) := by
  let a : I → A := fun k => (y - x) (σ⁻¹ k)
  have sa : ∑ k, a k = 0 := by
    dsimp only [a]
    rw [Equiv.sum_comp σ⁻¹ (y - x)]
    simp [Finset.sum_sub_distrib, hx, hy]
  refine ⟨_, (monodromy_iff C hne T _).mpr ⟨τ * σ⁻¹, a, sa, rfl⟩, ?_⟩
  intro k
  simp only [Perm.mul_apply, block_apply, shift_apply]
  simp [a]

end Balanced

section Independent
variable [DecidableEq I]

/-- A permutation supported on one block, as at the branch values over 0 or ±2. -/
def onBlock (i : I) : Perm A →* Perm (I × A) where
  toFun σ :=
    { toFun x := (x.1, if x.1 = i then σ x.2 else x.2)
      invFun x := (x.1, if x.1 = i then σ⁻¹ x.2 else x.2)
      left_inv := by rintro ⟨k,t⟩; by_cases e : k = i <;> simp [e]
      right_inv := by rintro ⟨k,t⟩; by_cases e : k = i <;> simp [e] }
  map_one' := by apply Perm.ext; rintro ⟨k,t⟩; simp
  map_mul' := by
    intro f g
    apply Perm.ext
    rintro ⟨k,t⟩
    by_cases e : k = i <;> simp [e]

theorem onBlock_apply (i k : I) (σ : Perm A) (x : A) :
    onBlock i σ (k,x) = (k, if k = i then σ x else x) := rfl

def independentGens (E : I → I → Prop) (L : I → Perm A → Prop) :
    Set (Perm (I × A)) :=
  {g | (∃ u v, E u v ∧ g = block A (swap u v)) ∨
       (∃ u σ, L u σ ∧ g = onBlock u σ)}

def independent (E : I → I → Prop) (L : I → Perm A → Prop) :=
  Subgroup.closure (independentGens E L)

def labels (L : I → Perm A → Prop) : Subgroup (Perm A) :=
  Subgroup.closure {σ | ∃ u, L u σ}

variable {E : I → I → Prop} {L : I → Perm A → Prop}

theorem pure_independent [Finite I] (C : Connected E) (σ : Perm I) :
    block A σ ∈ independent E L :=
  all_blocks C _ (fun u v huv => Subgroup.subset_closure (.inl ⟨u,v,huv,rfl⟩)) σ

/-- Forgetting the block index can only move a label in its one-block orbit. -/
theorem label_orbit {g : Perm (I × A)} (hg : g ∈ independent E L) :
    ∀ z, ∃ τ ∈ labels L, τ z.2 = (g z).2 := by
  change g ∈ Subgroup.closure (independentGens E L) at hg
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    rintro ⟨k,x⟩
    rcases hg with ⟨u,v,_,rfl⟩ | ⟨u,σ,hσ,rfl⟩
    · exact ⟨1,(labels L).one_mem,rfl⟩
    · by_cases e : k = u
      · exact ⟨σ,Subgroup.subset_closure ⟨u,hσ⟩,by simp [onBlock_apply,e]⟩
      · exact ⟨1,(labels L).one_mem,by simp [onBlock_apply,e]⟩
  | one => exact fun z => ⟨1,(labels L).one_mem,rfl⟩
  | mul f g _ _ hf hg =>
    intro z
    obtain ⟨σ,hs,es⟩ := hg z
    obtain ⟨τ,ht,et⟩ := hf (g z)
    exact ⟨τ * σ,(labels L).mul_mem ht hs,by rw [Perm.mul_apply,es,et,Perm.mul_apply]⟩
  | inv g _ hg =>
    intro z
    obtain ⟨σ,hs,es⟩ := hg (g⁻¹ z)
    rw [show g (g⁻¹ z) = z from g.apply_symm_apply _] at es
    exact ⟨σ⁻¹,(labels L).inv_mem hs,by rw [← es]; simp⟩

theorem onBlock_conjugate (i : I) (σ : Perm I) (τ : Perm A) :
    onBlock (σ i) τ = block A σ * onBlock i τ * (block A σ)⁻¹ := by
  rw [← map_inv]
  apply Perm.ext
  rintro ⟨k,t⟩
  obtain ⟨l,rfl⟩ := σ.surjective k
  simp only [Perm.mul_apply, block_apply, onBlock_apply]
  simp

/-- In particular the two involutions of the reciprocal case can be moved
to the same block, even if the chosen branch loops act on different ones. -/
theorem onBlock_mem [Finite I] (C : Connected E) (k : I) {τ : Perm A}
    (ht : τ ∈ labels L) : onBlock k τ ∈ independent E L := by
  suffices labels L ≤ (independent E L).comap (onBlock k) from this ht
  apply (Subgroup.closure_le _).mpr
  rintro σ ⟨i,hi⟩
  have hb : block A (swap i k) ∈ independent E L := pure_independent C _
  have hr : onBlock i σ ∈ independent E L := Subgroup.subset_closure (.inr ⟨i,σ,hi,rfl⟩)
  have hm := (independent E L).mul_mem ((independent E L).mul_mem hb hr)
    ((independent E L).inv_mem hb)
  rw [← onBlock_conjugate, swap_apply_left] at hm
  exact hm

theorem independent_choices [Fintype I] (C : Connected E)
    (T : SheetTransitive (independent E L)) (x y : I → A) :
    ∃ g ∈ independent E L, ∀ k, g (k,x k) = (k,y k) := by
  have aux : ∀ s : Finset I, ∃ g ∈ independent E L,
      ∀ k, g (k,x k) = (k,if k ∈ s then y k else x k) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1,(independent E L).one_mem,by simp⟩
    | @insert k s hk ih =>
      obtain ⟨g,hg,eg⟩ := ih
      obtain ⟨f,hf,ef⟩ := T (k,x k) (k,y k)
      obtain ⟨τ,ht,et⟩ := label_orbit hf (k,x k)
      rw [ef] at et
      change τ (x k) = y k at et
      refine ⟨onBlock k τ * g,(independent E L).mul_mem (onBlock_mem C k ht) hg,?_⟩
      intro j
      rw [Perm.mul_apply, eg, onBlock_apply]
      by_cases e : j = k <;> simp [e,hk,et]
  simpa using aux Finset.univ

theorem independent_ordered [Fintype I] (C : Connected E)
    (T : SheetTransitive (independent E L)) (σ τ : Perm I) (x y : I → A) :
    ∃ g ∈ independent E L, ∀ k, g (σ k,x k) = (τ k,y k) := by
  obtain ⟨g,hg,eg⟩ := independent_choices C T x y
  refine ⟨block A τ * g * block A σ⁻¹,
    (independent E L).mul_mem ((independent E L).mul_mem (pure_independent C τ) hg)
      (pure_independent C σ⁻¹),?_⟩
  intro k
  rw [Perm.mul_apply, block_apply, show σ⁻¹ (σ k) = k from σ.symm_apply_apply _,
    Perm.mul_apply,eg,block_apply]

end Independent
end RPH.Product
