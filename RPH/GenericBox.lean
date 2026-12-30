module

public import RPH.GenericPositive

@[expose] public section


/-! A finite box containing a relation of least affine degree, with a
uniform supply of lower rows for translating each monomial. -/
noncomputable section
open Module RPH.GenericBasis RPH.GenericJet
open scoped Classical
namespace RPH.GenericBox
variable {s l d : ℕ} {L B : ℤ} {E V : Type} [Field E] [AddCommGroup V] [Module E V]

abbrev Index (s l : ℕ) := (Fin s → ℤ) × (Fin l → ℕ)

def box (s l d : ℕ) (L B : ℤ) : Set (Index s l) :=
  {i | size i.2 ≤ d ∧ ∀ j, |i.1 j| + L * size i.2 ≤ B}

theorem finite (s l d : ℕ) (L B : ℤ) (hL : 0 ≤ L) : (box s l d L B).Finite := by
  have ht : (Set.univ.pi (fun _ : Fin s => Set.Icc (-B) B)).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  have hz : (Set.univ.pi (fun _ : Fin l => Set.Icc 0 d)).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  apply (ht.prod hz).subset
  rintro i ⟨hi,hj⟩
  constructor
  · intro j _
    exact abs_le.mp ((le_add_of_nonneg_right (mul_nonneg hL (Nat.cast_nonneg _))).trans (hj j))
  · intro j _
    exact ⟨Nat.zero_le _, (Finset.single_le_sum (f := i.2) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)).trans hi⟩

theorem step {i : Index s l} (hi : i ∈ box s l d L B)
    {D : Fin l → ℕ} (hd : size D + 1 = size i.2)
    {e : Fin s → ℤ} (he : ∀ j, |e j| ≤ L) :
    (i.1 + e,D) ∈ box s l d L B := by
  obtain ⟨h₀,h₁⟩ := hi
  refine ⟨show size D ≤ d by omega,fun j => ?_⟩
  change |i.1 j + e j| + L * size D ≤ B
  have h := h₁ j
  rw [← hd,Nat.cast_add,Nat.cast_one,mul_add,mul_one] at h
  linarith [abs_add_le (i.1 j) (e j),he j]

theorem supply {T : Finset (Fin s → ℤ)} (ht : ∀ e ∈ T, ∀ j, |e j| ≤ L)
    (i : ↥(box s l d L B)) (hi : size i.val.2 = d)
    (D : Fin l → ℕ) (hd : size D + 1 = d) (e : ↥T) :
    ∃ j : ↥(box s l d L B), j.val.2 = D ∧ j.val.1 = i.val.1 + e.val :=
  ⟨⟨_,step i.property (hd.trans hi.symm) (ht e e.property)⟩,rfl,rfl⟩

theorem contains (T : Finset (Fin s → ℤ)) (F : Finset (Index s l))
    (hd : ∀ i ∈ F, size i.2 ≤ d) :
    ∃ L B : ℤ, 1 ≤ L ∧ 0 ≤ B ∧ (∀ e ∈ T, ∀ j, |e j| ≤ L) ∧ (F : Set _) ⊆ box s l d L B := by
  obtain ⟨L,hL⟩ := Finite.exists_le (fun p : ↥T × Fin s => |p.1.val p.2|)
  obtain ⟨B,hB⟩ := Finite.exists_le (fun p : ↥F × Fin s =>
    |p.1.val.1 p.2| + max 1 L * (size p.1.val.2 : ℤ))
  refine ⟨max 1 L,max 0 B,le_max_left _ _,le_max_left _ _,fun e he j =>
    (hL (⟨e,he⟩,j)).trans (le_max_right _ _),fun i hi => ⟨hd i hi,fun j => ?_⟩⟩
  exact (hB (⟨i,hi⟩,j)).trans (le_max_right _ _)

def degree (i : ↥(box s l d L B)) : ℕ := size i.val.2

theorem select_box (x : Index s l → V) (T : Finset (Fin s → ℤ))
    (hn : ¬LinearIndependent E x)
    (hzero : LinearIndepOn E x {i | size i.2 = 0}) :
    ∃ (d : ℕ) (L B : ℤ), 0 < d ∧ 1 ≤ L ∧ 0 ≤ B ∧
      (∀ e ∈ T, ∀ j, |e j| ≤ L) ∧
      Nonempty (Selection E degree (imageRow E (fun i : ↥(box s l d L B) => x i)) d) := by
  obtain ⟨d,F,hd,hl,hbad⟩ := finite_relation (fun i => size i.2) x hn
  have hp : 0 < d := by
    by_contra! h
    exact hbad (hzero.mono fun i hi => Nat.eq_zero_of_le_zero ((hd i hi).trans h))
  obtain ⟨L,B,hL,hB,hT,hF⟩ := contains T F hd
  refine ⟨d,L,B,hp,hL,hB,hT,image_selection (fun i => i.property.1) ?_ ?_⟩
  · let e : ↥{i : ↥(box s l d L B) | degree i < d} → ↥{i : Index s l | size i.2 < d} :=
      fun i => ⟨i.val,i.property⟩
    have he : Function.Injective e := by
      intro i j hij
      exact Subtype.ext (Subtype.ext (congrArg (fun t : ↥{i : Index s l | size i.2 < d} => t.val) hij))
    exact LinearIndependent.comp hl e he
  · intro hi
    apply hbad
    let e : ↥F → ↥(box s l d L B) := fun i => ⟨i,hF i.property⟩
    exact hi.comp e (fun _ _ h => Subtype.ext (congrArg (fun t : ↥(box s l d L B) => t.val) h))

end RPH.GenericBox
