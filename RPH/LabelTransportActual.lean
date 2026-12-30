module

public import RPH.LabelTransportLocal
public import RPH.LabelTransportIndependent
public import RPH.LabelTransportCycle

@[expose] public section

/-! Pass from indexed local permutations of the actual sheets to the
finite models and then return the ordered choices to those same sheets. -/
noncomputable section
open Equiv RPH.Product
open scoped Classical
namespace RPH.LabelTransport

variable {I J A S K : Type*} [DecidableEq I]
variable (u v : J → I) (e : S ≃ I × A) (P : J → Perm S)

def generated (W : K → Perm S) : Subgroup (Perm S) :=
  Subgroup.closure (Set.range P ∪ Set.range W)

def crossingLabels (h : ∀ j, Interchange (u j) (v j) (e.permCongr (P j))) :
    J → Perm A := fun j => (h j).bijection

def localLabels (W : K → Perm S) (w : K → I)
    (h : ∀ l, Supported (w l) (e.permCongr (W l))) (i : I) (p : Perm A) : Prop :=
  ∃ l, w l = i ∧ p = (h l).bijection

theorem crossing_image (hne : ∀ j, u j ≠ v j)
    (h : ∀ j, Interchange (u j) (v j) (e.permCongr (P j))) :
    e.permCongr '' Set.range P = moves u v (crossingLabels u v e P h) := by
  ext g
  constructor
  · rintro ⟨_,⟨j,rfl⟩,rfl⟩
    exact ⟨j,(h j).as_cross (hne j)⟩
  · rintro ⟨j,rfl⟩
    exact ⟨_,⟨j,rfl⟩,(h j).as_cross (hne j)⟩

theorem local_image (W : K → Perm S) (w : K → I)
    (h : ∀ l, Supported (w l) (e.permCongr (W l))) :
    e.permCongr '' Set.range W = loops (localLabels e W w h) := by
  ext g
  constructor
  · rintro ⟨_,⟨l,rfl⟩,rfl⟩
    exact ⟨_,_,⟨l,rfl,rfl⟩,(h l).as_loop⟩
  · rintro ⟨_,_,⟨l,rfl,rfl⟩,rfl⟩
    exact ⟨_,⟨l,rfl⟩,(h l).as_loop⟩

theorem tree_model (hne : ∀ j, u j ≠ v j)
    (h : ∀ j, Interchange (u j) (v j) (e.permCongr (P j)))
    (W : K → Perm S) (w : K → I) (hl : ∀ l, Supported (w l) (e.permCongr (W l))) :
    change e (generated P W) = group u v (crossingLabels u v e P h) (localLabels e W w hl) := by
  rw [generated,change_closure,Set.image_union,crossing_image u v e P hne h,
    local_image e W w hl,group]

variable [Fintype I] [Nonempty I] [Fintype J]

theorem actual_tree [Nonempty A] (hne : ∀ j, u j ≠ v j)
    (hn : Fintype.card J + 1 = Fintype.card I)
    (h : ∀ j, Interchange (u j) (v j) (e.permCongr (P j)))
    (W : K → Perm S) (w : K → I) (hl : ∀ l, Supported (w l) (e.permCongr (W l)))
    (T : ∀ x y, ∃ g ∈ generated P W, g x = y)
    (π τ : Perm I) (x y : I → A) :
    ∃ g ∈ generated P W, ∀ k, g (e.symm (π k,x k)) = e.symm (τ k,y k) := by
  have he := tree_model u v e P hne h W w hl
  have ht := transitive_change T e
  refine pull e (fun k => e.symm (π k,x k)) (fun k => e.symm (τ k,y k)) ?_
  rw [he] at ht ⊢
  simp only [apply_symm_apply]
  exact tree_ordered u v _ _ hne hn ht π τ x y

variable {N : ℕ} [NeZero N]

omit [Fintype I] [Nonempty I] [Fintype J] in
theorem deck (f : S ≃ I × ZMod N)
    (h : ∀ j, Interchange (u j) (v j) (f.permCongr (P j)))
    (hd : ∀ j, Commute (f.permCongr (P j)) (shift (fun _ => 1))) :
    ∀ j, crossingLabels u v f P h j ∈ translations (ZMod N) := by
  intro j
  apply cyclic_translation
  intro t
  exact congrArg Prod.snd (DFunLike.congr_fun (hd j).eq (u j,t))

theorem actual_cycle (f : S ≃ I × ZMod N) (hne : ∀ j, u j ≠ v j)
    (hn : Fintype.card J = Fintype.card I)
    (h : ∀ j, Interchange (u j) (v j) (f.permCongr (P j)))
    (hd : ∀ j, Commute (f.permCongr (P j)) (shift (fun _ => 1)))
    (T : ∀ x y, ∃ g ∈ Subgroup.closure (Set.range P), g x = y) :
    (∀ g, g ∈ Subgroup.closure (Set.range P) ↔
        ∃ (π : Perm I) (a : I → ZMod N), (∑ k, a k) = 0 ∧
          f.permCongr g = block (ZMod N) π * shift a) ∧
    ∀ (π τ : Perm I) (x y : I → ZMod N) (b : ZMod N),
      (∑ k, x k) = b → (∑ k, y k) = b →
      ∃ g ∈ Subgroup.closure (Set.range P),
        ∀ k, g (f.symm (π k,x k)) = f.symm (τ k,y k) := by
  have he : change f (Subgroup.closure (Set.range P)) =
      edgeGroup u v (crossingLabels u v f P h) := by
    rw [change_closure,crossing_image u v f P hne h,edgeGroup]
  have ht := transitive_change T f
  rw [he] at ht
  have hσ := deck u v P f h hd
  constructor
  · intro g
    rw [← in_change f,he]
    exact cycle_group u v _ hne hσ hn ht (f.permCongr g)
  · intro π τ x y b hx hy
    refine pull f (fun k => f.symm (π k,x k)) (fun k => f.symm (τ k,y k)) ?_
    rw [he]
    simp only [apply_symm_apply]
    exact cycle_ordered u v _ hne hσ hn ht π τ x y b hx hy

end RPH.LabelTransport
