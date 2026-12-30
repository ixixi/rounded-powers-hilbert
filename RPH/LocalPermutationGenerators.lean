module

public import RPH.LocalPermutationLabels

@[expose] public section


/-! Choosing the stems simultaneously for all the local permutations. -/
noncomputable section
open Polynomial Equiv RPH.RationalCover RPH.LabelTransport
open RPH.Meridian (Based)
open scoped Classical
namespace RPH.LocalPermutation

variable {V : Finset ℂ} {p q f : ℂ[X]} {d N k : ℕ} {t : Base V}
    {L S : Type*} [DecidableEq L]

theorem generators {J : Type} (e : J ≃ ↥V)
    (P : J → FundamentalGroup (Base V) t → Prop) (hp : ∀ j, Near (e j) (P j)) :
    ∃ γ : J → FundamentalGroup (Base V) t, Subgroup.closure (Set.range γ) = ⊤ ∧
      ∀ j, P j (γ j) := by
  choose δ hδ h using hp
  obtain ⟨b,hb,hg⟩ := Meridian.exists_generators t (δ ∘ e.symm) (fun _ => hδ _)
  refine ⟨fun j => (b (e j)).cls,?_,?_⟩
  · change Subgroup.closure (Set.range ((fun v => (b v).cls) ∘ e)) = ⊤
    rw [e.surjective.range_comp,hg]
  · intro j
    exact h j _ (by simpa using hb (e j))

theorem split {J D : Type} (e : J ⊕ D ≃ ↥V)
    (P Q : FundamentalGroup (Base V) t → Prop)
    (hp : ∀ j, Near (e (.inl j)) P) (hq : ∀ j, Near (e (.inr j)) Q) :
    ∃ (γ : J → FundamentalGroup (Base V) t) (δ : D → FundamentalGroup (Base V) t),
      Subgroup.closure (Set.range γ ∪ Set.range δ) = ⊤ ∧
      (∀ j, P (γ j)) ∧ ∀ j, Q (δ j) := by
  let A : J ⊕ D → FundamentalGroup (Base V) t → Prop :=
    Sum.elim (fun _ => P) (fun _ => Q)
  obtain ⟨γ,hg,ha⟩ := generators e A (by rintro (j|l); exact hp j; exact hq l)
  exact ⟨_,_,split_generators γ (Equiv.refl _) hg,fun j => ha (.inl j),fun i => ha (.inr i)⟩

theorem boundary_chart {J D : Type} [Finite J] [Finite D] (u : J → ℂ) (w : D → ℂ)
    (v : Finset ℂ) (hu : ∀ j, u j ∈ v) (hw : ∀ i, w i ∈ v)
    (hi : Function.Injective u) (hj : Function.Injective w)
    (hd : ∀ j i, u j ≠ w i) (hc : Nat.card J + Nat.card D = v.card) :
    ∃ e : J ⊕ D ≃ ↥v, (∀ j, (e (.inl j)).val = u j) ∧
      ∀ i, (e (.inr i)).val = w i := by
  let f : J ⊕ D → ↥v := Sum.elim (fun j => ⟨u j,hu j⟩) (fun i => ⟨w i,hw i⟩)
  have hf : Function.Injective f := by
    rintro (j|i) (k|l) he
    · exact congrArg Sum.inl (hi (congrArg Subtype.val he))
    · exact (hd j l (congrArg Subtype.val he)).elim
    · exact (hd k i (congrArg Subtype.val he.symm)).elim
    · exact congrArg Sum.inr (hj (congrArg Subtype.val he))
  have hc' : Nat.card (J ⊕ D) = Nat.card ↥v := by
    rw [Nat.card_sum,hc,Nat.card_eq_fintype_card,Fintype.card_coe]
  exact ⟨Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨hf,hc'⟩),
    fun _ => rfl,fun _ => rfl⟩

theorem other_value (h : Critical.Simple f.derivative f) {t : ℂ}
    (ht : ∀ x, f.derivative.eval x = 0 → f.eval x ≠ t) (v : ℂ)
    (hv : v ∈ critical f) : v ≠ t := by
  change v ∈ (↑(critical f) : Set ℂ) at hv
  rw [critical_eq h] at hv
  obtain ⟨x,hx,rfl⟩ := hv
  exact ht x hx

theorem free_chart (hd : 2 ≤ d) (hf : f.natDegree = d) (h : Critical.Free f) :
    ∃ e : ↥(critical f) ⊕ Unit ≃ ↥(freePoints f),
      (∀ j, (e (.inl j)).val = j.val) ∧ ∀ i, (e (.inr i)).val = f.eval 0 := by
  apply boundary_chart Subtype.val (fun _ => f.eval 0) (freePoints f)
    (fun j => Finset.mem_insert_of_mem j.property) (fun _ => Finset.mem_insert_self _ _)
    Subtype.val_injective (fun _ _ _ => Subsingleton.elim _ _)
    (fun j _ => other_value h.1 h.2 _ j.property)
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,critical_count h.1 hf,
    Nat.card_eq_fintype_card,Fintype.card_unit,(freeLine hd hf h one_pos).1]
  omega

def signed (i : Bool) : ℂ := if i then -2 else 2

theorem pair_chart (hd : 2 ≤ d) (hf : f.natDegree = d) (h : Critical.Pair f) :
    ∃ e : ↥(critical f) ⊕ Bool ≃ ↥(pairPoints f),
      (∀ j, (e (.inl j)).val = j.val) ∧ ∀ i, (e (.inr i)).val = f.eval (signed i) := by
  obtain ⟨hc,_,hp,hm⟩ := pairLine hd hf h
  apply boundary_chart Subtype.val (fun i => f.eval (signed i)) (pairPoints f)
    (fun j => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem j.property))
    (by rintro (_|_); exact hp; exact hm) Subtype.val_injective
  · rintro (_|_) (_|_) he
    · rfl
    · exact (h.2.1 he).elim
    · exact (h.2.1 he.symm).elim
    · rfl
  · rintro j (_|_)
    · exact other_value h.1 h.2.2.1 _ j.property
    · exact other_value h.1 h.2.2.2 _ j.property
  · rw [Nat.card_eq_fintype_card,Fintype.card_coe,critical_count h.1 hf,
      Nat.card_eq_fintype_card,Fintype.card_bool,hc]
    omega

end RPH.LocalPermutation
