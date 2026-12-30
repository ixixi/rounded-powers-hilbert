module

public import RPH.LabelTransportGraph

@[expose] public section

/-! The tree case with any collection of loops supported on individual blocks. -/
noncomputable section
open Equiv RPH.Product
open scoped Classical
namespace RPH.LabelTransport

variable {I J A : Type*} [DecidableEq I]
variable (u v : J → I) (σ : J → Perm A) (L : I → Perm A → Prop)

def transported (B : I → Perm A) (i : I) (p : Perm A) : Prop :=
  ∃ q, L i q ∧ p = B i * q * (B i)⁻¹

variable [Fintype J]

theorem pure_tree (hne : ∀ e, u e ≠ v e)
    (B : I → Perm A) (he : ∀ e, B (v e) * σ e = B (u e)) :
    change (charts B) (group u v σ L) =
      independent (edges u v Finset.univ) (transported L B) := by
  rw [group,change_closure,independent]
  congr 1
  apply Set.ext
  intro g
  constructor
  · rintro ⟨f,hf,rfl⟩
    rcases hf with ⟨e,rfl⟩ | ⟨i,p,hp,rfl⟩
    · exact .inl ⟨_,_,⟨e,Finset.mem_univ _,rfl,rfl⟩,pure_cross B (hne e) (he e)⟩
    · exact .inr ⟨i,_,⟨p,hp,rfl⟩,loop_change B i p⟩
  · rintro (⟨_,_,⟨e,_,rfl,rfl⟩,rfl⟩ | ⟨i,_,⟨p,hp,rfl⟩,rfl⟩)
    · exact ⟨_,.inl ⟨e,rfl⟩,pure_cross B (hne e) (he e)⟩
    · exact ⟨_,.inr ⟨i,p,hp,rfl⟩,loop_change B i p⟩

variable [Fintype I] [Nonempty I]

theorem align_tree (hne : ∀ e, u e ≠ v e)
    (hc : Connected (edges u v Finset.univ)) (hn : Fintype.card J + 1 = Fintype.card I) :
    ∃ B : I → Perm A, (∀ e, B (v e) * σ e = B (u e)) ∧
      change (charts B) (group u v σ L) =
        independent (edges u v Finset.univ) (transported L B) := by
  obtain ⟨s,B,hs,_,_,hb⟩ := spanning u v hc σ ⊤ (fun _ => trivial)
  have eq := Finset.eq_univ_of_card s (Nat.add_right_cancel (hs.trans hn.symm))
  subst s
  have he (e) := hb e (Finset.mem_univ _)
  exact ⟨B,he,pure_tree u v σ L hne B he⟩

/-- The same group of label permutations is available independently at
every block, and acts transitively on labels. -/
theorem tree_labels [Nonempty A] (hne : ∀ e, u e ≠ v e)
    (hn : Fintype.card J + 1 = Fintype.card I) (T : SheetTransitive (group u v σ L)) :
    ∃ B : I → Perm A, (∀ e, B (v e) * σ e = B (u e)) ∧
      change (charts B) (group u v σ L) =
        independent (edges u v Finset.univ) (transported L B) ∧
      (∀ p, block A p ∈ change (charts B) (group u v σ L)) ∧
      (∀ i p, p ∈ labels (transported L B) →
        onBlock i p ∈ change (charts B) (group u v σ L)) ∧
      ∀ x y : A, ∃ p ∈ labels (transported L B), p x = y := by
  have hc := connected u v σ L T
  obtain ⟨B,hB,he⟩ := align_tree u v σ L hne hc hn
  refine ⟨B,hB,he,?_,?_,?_⟩
  · rw [he]
    exact pure_independent hc
  · rw [he]
    exact fun i _ hp => onBlock_mem hc i hp
  · intro x y
    let i := Classical.arbitrary I
    obtain ⟨g,hg,h⟩ := transitive_change T (charts B) (i,x) (i,y)
    rw [he] at hg
    obtain ⟨p,hp,hp'⟩ := label_orbit hg (i,x)
    rw [h] at hp'
    exact ⟨p,hp,hp'⟩

theorem tree_ordered [Nonempty A] (hne : ∀ e, u e ≠ v e)
    (hn : Fintype.card J + 1 = Fintype.card I) (T : SheetTransitive (group u v σ L))
    (π τ : Perm I) (x y : I → A) :
    ∃ g ∈ group u v σ L, ∀ k, g (π k,x k) = (τ k,y k) := by
  have hc := connected u v σ L T
  obtain ⟨B,_,he⟩ := align_tree u v σ L hne hc hn
  have ht : SheetTransitive (change (charts B) (group u v σ L)) :=
    transitive_change T (charts B)
  refine pull (charts B) (fun k => (π k,x k)) (fun k => (τ k,y k)) ?_
  rw [he] at ht ⊢
  exact independent_ordered hc ht π τ (fun k => B (π k) (x k)) (fun k => B (τ k) (y k))

end RPH.LabelTransport
