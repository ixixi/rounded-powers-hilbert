module

public import RPH.Product
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-! Growing a spanning tree and transporting labels at the same time.
An edge index is retained even when both endpoints agree with another edge. -/
noncomputable section
open Equiv RPH.Product Relation
open scoped Classical
namespace RPH.LabelTransport

variable {I J A : Type*}

def edges (u v : J → I) (s : Finset J) (x y : I) : Prop :=
  ∃ j ∈ s, u j = x ∧ v j = y

def path (u v : J → I) (s : Finset J) : I → I → Prop :=
  ReflTransGen (fun x y => edges u v s x y ∨ edges u v s y x)

theorem path_insert (u v : J → I) (s : Finset J) (j : J) {x y : I}
    (h : path u v s x y) : path u v (insert j s) x y := by
  have hsub : edges u v s ≤ edges u v (insert j s) := by
    rintro _ _ ⟨l,hl,rfl,rfl⟩
    exact ⟨l,Finset.mem_insert_of_mem hl,rfl,rfl⟩
  exact ReflTransGen.mono (fun a b => Or.imp (hsub a b) (hsub b a)) x y h

variable (u v : J → I)

theorem crossing [Fintype I] [Fintype J] (hc : Connected (edges u v Finset.univ))
    {S : Finset I} (hne : S.Nonempty) (h : S ≠ Finset.univ) :
    ∃ e, ¬ (u e ∈ S ↔ v e ∈ S) := by
  by_contra! hn
  obtain ⟨x,hx⟩ := hne
  apply h
  apply Finset.eq_univ_of_forall
  intro y
  induction hc x y with
  | refl => exact hx
  | @tail z t _ he ih =>
    rcases he with ⟨j,_,rfl,rfl⟩ | ⟨j,_,rfl,rfl⟩
    · exact (hn j).mp ih
    · exact (hn j).mpr ih

/-- The graph on S has one fewer selected edge than vertices, all vertices
of S communicate, and the new labels agree across every selected edge. -/
def feasible (σ : J → Perm A) (D : Subgroup (Perm A)) (S : Finset I) : Prop :=
  ∃ (s : Finset J) (B : I → Perm A), s.card + 1 = S.card ∧
    (∀ e ∈ s, u e ∈ S ∧ v e ∈ S) ∧
    (∀ x ∈ S, ∀ y ∈ S, path u v s x y) ∧
    (∀ i, B i ∈ D) ∧ (∀ e ∈ s, B (v e) * σ e = B (u e))

theorem grow (σ : J → Perm A) (D : Subgroup (Perm A)) (hσ : ∀ e, σ e ∈ D)
    {S : Finset I} (hS : feasible u v σ D S) (j : J)
    (hj : ¬ (u j ∈ S ↔ v j ∈ S)) :
    ∃ T, feasible u v σ D T ∧ S.card < T.card := by
  obtain ⟨s,B,hn,hi,hp,hB,hf⟩ := hS
  have hj' : j ∉ s := fun h => hj (iff_of_true (hi _ h).1 (hi _ h).2)
  obtain ⟨a,b,p,ha,hb,he,hD,hw⟩ :
      ∃ (a b : I) (p : Perm A), a ∈ S ∧ b ∉ S ∧
        ((u j = a ∧ v j = b) ∨ (u j = b ∧ v j = a)) ∧ p ∈ D ∧
        ∀ C : I → Perm A, C a = B a → C b = p → C (v j) * σ j = C (u j) := by
    by_cases h : u j ∈ S
    · refine ⟨u j,v j,B (u j) * (σ j)⁻¹,h,fun h' => hj (iff_of_true h h'),
        .inl ⟨rfl,rfl⟩,D.mul_mem (hB _) (D.inv_mem (hσ j)),?_⟩
      intro C h₁ h₂
      rw [h₂,h₁,inv_mul_cancel_right]
    · refine ⟨v j,u j,B (v j) * σ j,by by_contra h'; exact hj (iff_of_false h h'),
        h,.inr ⟨rfl,rfl⟩,D.mul_mem (hB _) (hσ j),?_⟩
      intro C h₁ h₂
      rw [h₂,h₁]
  let C : I → Perm A := fun x => if x = b then p else B x
  have eq (x) (hx : x ∈ S) : C x = B x := by
    have h : x ≠ b := by rintro rfl; contradiction
    simp [C,h]
  let t := insert j s
  have he' : edges u v t a b ∨ edges u v t b a := by
    rcases he with h | h
    · exact .inl ⟨j,Finset.mem_insert_self _ _,h⟩
    · exact .inr ⟨j,Finset.mem_insert_self _ _,h⟩
  refine ⟨insert b S,⟨t,C,?_,?_,?_,?_,?_⟩,by simp [hb]⟩
  · simp [t,hj',hb,hn]
  · intro e he₁
    rcases Finset.mem_insert.mp he₁ with rfl | h
    · rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [ha]
    · exact ⟨Finset.mem_insert_of_mem (hi _ h).1,Finset.mem_insert_of_mem (hi _ h).2⟩
  · intro x hx y hy
    have aux (i) (hi : i ∈ S) (k) (hk : k ∈ S) : path u v t i k :=
      path_insert _ _ _ _ (hp i hi k hk)
    rcases Finset.mem_insert.mp hx with rfl | h1 <;>
      rcases Finset.mem_insert.mp hy with rfl | h2
    · exact .refl
    · exact ReflTransGen.head he'.symm (aux a ha y h2)
    · exact ReflTransGen.tail (aux x h1 a ha) he'
    · exact aux x h1 y h2
  · intro x
    unfold C
    split <;> first | exact hD | exact hB _
  · intro e he₁
    rcases Finset.mem_insert.mp he₁ with rfl | h
    · exact hw C (eq _ ha) (by simp [C])
    · rw [eq _ (hi _ h).2,eq _ (hi _ h).1,hf e h]

theorem spanning [Fintype I] [Nonempty I] [Fintype J]
    (hc : Connected (edges u v Finset.univ)) (σ : J → Perm A)
    (D : Subgroup (Perm A)) (hσ : ∀ e, σ e ∈ D) :
    ∃ (s : Finset J) (B : I → Perm A), s.card + 1 = Fintype.card I ∧
      Connected (edges u v s) ∧ (∀ i, B i ∈ D) ∧ (∀ e ∈ s, B (v e) * σ e = B (u e)) := by
  let F := Finset.univ.filter (feasible u v σ D)
  have hm (S) : S ∈ F ↔ feasible u v σ D S := by simp [F]
  have hne : F.Nonempty := by
    let r := Classical.arbitrary I
    refine ⟨{r},(hm _).mpr ⟨∅,fun _ => 1,by simp,by simp,?_,fun _ => D.one_mem,by simp⟩⟩
    intro x hx y hy
    rw [Finset.mem_singleton.mp hx,Finset.mem_singleton.mp hy]
    exact .refl
  obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image F Finset.card hne
  have h₁ := (hm S).mp hS
  have h : S = Finset.univ := by
    by_contra h
    have hn : S.Nonempty := by
      obtain ⟨s,_,e,-⟩ := h₁
      exact Finset.card_pos.mp (by rw [← e]; exact Nat.succ_pos _)
    obtain ⟨e,he⟩ := crossing u v hc hn h
    obtain ⟨T,hT,hlt⟩ := grow u v σ D hσ h₁ e he
    exact (hmax T ((hm _).mpr hT)).not_gt hlt
  subst S
  obtain ⟨s,B,hc',_,hp,hB,hf⟩ := h₁
  exact ⟨s,B,hc'.trans Finset.card_univ,fun x y => hp x (Finset.mem_univ _)
    y (Finset.mem_univ _),hB,hf⟩

end RPH.LabelTransport
