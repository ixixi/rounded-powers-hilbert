module

public import RPH.LabelTransportTranslation

@[expose] public section

/-! A connected multigraph with one extra edge gives the balanced group. -/
noncomputable section
open Equiv RPH.Product
open scoped Classical
namespace RPH.LabelTransport

variable {I J A : Type*} [DecidableEq I] [AddCommGroup A]
variable (u v : J → I) (σ : J → Perm A)
variable [Fintype J]

theorem one_extra (hne : ∀ j, u j ≠ v j) (s : Finset J) (e : J)
    (hs : sᶜ = {e}) (B : I → Perm A) (hb : ∀ j ∈ s, B (v j) * σ j = B (u j))
    (h : A) (he : (charts B).permCongr (cross (u e) (v e) (σ e)) =
      block A (swap (u e) (v e)) * shift (transfer (u e) (v e) h)) :
    change (charts B) (edgeGroup u v σ) = monodromy (edges u v s) (u e) (v e) h := by
  rw [edgeGroup,change_closure,monodromy]
  congr 1
  apply Set.ext
  intro g
  constructor
  · rintro ⟨_,⟨j,rfl⟩,rfl⟩
    by_cases hj : j ∈ s
    · exact .inl ⟨_,_,⟨j,hj,rfl,rfl⟩,pure_cross B (hne j) (hb j hj)⟩
    have hje : j = e := by
      have hm := Finset.mem_compl.mpr hj
      rw [hs,Finset.mem_singleton] at hm
      exact hm
    subst j
    exact .inr he
  · rintro (⟨_,_,⟨j,hj,rfl,rfl⟩,rfl⟩ | rfl)
    · exact ⟨_,⟨j,rfl⟩,pure_cross B (hne j) (hb j hj)⟩
    · exact ⟨_,⟨e,rfl⟩,he⟩

variable [Fintype I] [Nonempty I]

theorem align_cycle (hne : ∀ j, u j ≠ v j) (hσ : ∀ j, σ j ∈ translations A)
    (hc : Connected (edges u v Finset.univ)) (hn : Fintype.card J = Fintype.card I) :
    ∃ (s : Finset J) (e : J) (B : I → Perm A) (h : A), sᶜ = {e} ∧
      Connected (edges u v s) ∧ (∀ i, B i ∈ translations A) ∧
      (∀ j ∈ s, (charts B).permCongr (cross (u j) (v j) (σ j)) =
        block A (swap (u j) (v j))) ∧
      (charts B).permCongr (cross (u e) (v e) (σ e)) =
        block A (swap (u e) (v e)) * shift (transfer (u e) (v e) h) ∧
      change (charts B) (edgeGroup u v σ) = monodromy (edges u v s) (u e) (v e) h := by
  obtain ⟨s,B,hs,ht,hB,hb⟩ := spanning u v hc σ (translations A) hσ
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp (show sᶜ.card = 1 by
    rw [Finset.card_compl,hn,← hs]; omega)
  let p := B (v e) * σ e * (B (u e))⁻¹
  have hp : p ∈ translations A := (translations A).mul_mem
    ((translations A).mul_mem (hB _) (hσ _)) ((translations A).inv_mem (hB _))
  have hlast := (cross_change B (hne e) (σ e)).trans (opposite (hne e) hp)
  exact ⟨s,e,B,p 0,he,ht,hB,fun j hj => pure_cross B (hne j) (hb j hj),hlast,
    one_extra u v σ hne s e he B hb _ hlast⟩

/-- Transitivity forces the last shift to generate the whole label group. -/
theorem cycle_generator (hne : ∀ j, u j ≠ v j) (hσ : ∀ j, σ j ∈ translations A)
    (hn : Fintype.card J = Fintype.card I) (T : SheetTransitive (edgeGroup u v σ)) :
    ∃ (s : Finset J) (e : J) (B : I → Perm A) (h : A), sᶜ = {e} ∧
      Connected (edges u v s) ∧ (∀ i, B i ∈ translations A) ∧
      change (charts B) (edgeGroup u v σ) = monodromy (edges u v s) (u e) (v e) h ∧
      SheetTransitive (monodromy (edges u v s) (u e) (v e) h) ∧
      (∀ p, block A p ∈ change (charts B) (edgeGroup u v σ)) ∧
      (∀ a : A, a ∈ AddSubgroup.zmultiples h) := by
  obtain ⟨s,e,B,h,hs,hc,hB,_,_,he⟩ :=
    align_cycle u v σ hne hσ (connected_edges u v σ T) hn
  have ht : SheetTransitive (change (charts B) (edgeGroup u v σ)) :=
    transitive_change T (charts B)
  rw [he] at ht
  refine ⟨s,e,B,h,hs,hc,hB,he,ht,?_,edge_generates ht⟩
  rw [he]
  exact pure_mem hc

/-- The zero-sum description is independent of the initial choice of origins. -/
theorem cycle_group (hne : ∀ j, u j ≠ v j) (hσ : ∀ j, σ j ∈ translations A)
    (hn : Fintype.card J = Fintype.card I) (T : SheetTransitive (edgeGroup u v σ))
    (g : Perm (I × A)) :
    g ∈ edgeGroup u v σ ↔
      ∃ (π : Perm I) (a : I → A), (∑ k, a k) = 0 ∧ g = block A π * shift a := by
  obtain ⟨s,e,B,h,_,hc,hB,he,ht,_,_⟩ := cycle_generator u v σ hne hσ hn T
  rw [← in_change (charts B),he,monodromy_iff hc (hne e) ht]
  exact balance_iff B hB g

theorem cycle_ordered (hne : ∀ j, u j ≠ v j) (hσ : ∀ j, σ j ∈ translations A)
    (hn : Fintype.card J = Fintype.card I) (T : SheetTransitive (edgeGroup u v σ))
    (π τ : Perm I) (x y : I → A) (b : A) (hx : ∑ k, x k = b) (hy : ∑ k, y k = b) :
    ∃ g ∈ edgeGroup u v σ, ∀ k, g (π k,x k) = (τ k,y k) := by
  obtain ⟨s,e,B,h,_,hc,hB,he,ht,_,_⟩ := cycle_generator u v σ hne hσ hn T
  refine pull (charts B) (fun k => (π k,x k)) (fun k => (τ k,y k)) ?_
  rw [he]
  exact ordered_transitive hc (hne e) ht π τ
    (fun k => B (π k) (x k)) (fun k => B (τ k) (y k)) _
    (sum_transport B hB π x b hx) (sum_transport B hB τ y b hy)

end RPH.LabelTransport
