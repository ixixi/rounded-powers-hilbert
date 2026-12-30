module

public import RPH.Resolvent

@[expose] public section


/-! Free orbits of root orderings and the divisibility test for the subset resolvent. -/
noncomputable section
open Equiv Polynomial
namespace RPH
variable {k : ℕ} {K L : Type} [Field K] [Field L]

/-- The permutation action on the roots, as a homomorphism. -/
def rootActionHom (P : Polynomial K) : Absolute K →* Perm (RootSpace P) where
  toFun := rootAction P
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

/-- Transport the action on the specialized roots to the original labels. -/
def specialActionHom {P : Polynomial K} {Q : Polynomial L} (e : RootSpace P ≃ RootSpace Q) :
    Absolute L →* Perm (RootSpace P) :=
  e.symm.permCongrHom.toMonoidHom.comp (rootActionHom Q)

theorem genericImage_eq_range (P : Polynomial K) :
    genericImage P = ↑(rootActionHom P).range := rfl

theorem specialImage_eq_range {P : Polynomial K} {Q : Polynomial L}
    (e : RootSpace P ≃ RootSpace Q) :
    specialImage e = ↑(specialActionHom e).range := rfl

/-- Every ordering has a full orbit since right multiplication by it is injective. -/
theorem ordering_orbit {α : Type} (G : Subgroup (Perm α)) (x : Perm α) :
    Stable G ((fun g => g * x) '' (G : Set (Perm α))) ∧
    ((fun g => g * x) '' (G : Set (Perm α))).ncard = (G : Set (Perm α)).ncard := by
  refine ⟨?_, Set.ncard_image_of_injective _ (mul_left_injective x)⟩
  rintro g hg _ ⟨h, hh, rfl⟩
  exact ⟨g * h, G.mul_mem hg hh, mul_assoc g h x⟩

/-- Removing one orbit leaves an invariant set. Induction includes the empty set. -/
theorem Stable.ncard_dvd {α : Type} [Finite α] (G : Subgroup (Perm α))
    {A : Set (Perm α)} (hs : Stable G A) : (G : Set (Perm α)).ncard ∣ A.ncard := by
  induction A using WellFounded.induction (measure Set.ncard).wf with
  | h A ih =>
    obtain rfl | ⟨x, hx⟩ := A.eq_empty_or_nonempty
    · rw [Set.ncard_empty]; exact dvd_zero _
    let B := (fun g => g * x) '' (G : Set (Perm α))
    have hB : B ⊆ A := by
      rintro _ ⟨g, hg, rfl⟩
      exact hs g hg x hx
    have hxB : x ∈ B := ⟨1, G.one_mem, one_mul x⟩
    have hlt : (A \ B).ncard < A.ncard :=
      Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun h => (h hx).2 hxB⟩
    obtain ⟨hstable, hcard⟩ := ordering_orbit G x
    have hrest : Stable G (A \ B) := by
      rintro g hg y ⟨hy, hyB⟩
      refine ⟨hs g hg y hy, fun h => hyB ?_⟩
      simpa only [inv_mul_cancel_left] using hstable _ (G.inv_mem hg) _ h
    rw [← Set.ncard_sdiff_add_ncard_of_subset hB]
    exact dvd_add (ih _ hlt hrest) (dvd_of_eq hcard.symm)

theorem genericImage_dvd {P : Polynomial K} {A : Set (Perm (RootSpace P))}
    (hs : Stable (genericImage P) A) : (genericImage P).ncard ∣ A.ncard := by
  rw [genericImage_eq_range] at hs ⊢
  exact hs.ncard_dvd _

theorem specialImage_dvd {P : Polynomial K} {Q : Polynomial L}
    {e : RootSpace P ≃ RootSpace Q} {A : Set (Perm (RootSpace P))}
    (hs : Stable (specialImage e) A) : (specialImage e).ncard ∣ A.ncard := by
  rw [specialImage_eq_range] at hs ⊢
  exact hs.ncard_dvd _

/-- The generic obstruction in the diagram of root tests. -/
theorem genericImage_no_small_stable (p : Polynomial K) {j : ℕ} (hpos : 0 < j)
    (hlt : j < (genericImage p).ncard) :
    ¬ ∃ A : Set (Perm (RootSpace p)), A.ncard = j ∧ Stable (genericImage p) A := by
  rintro ⟨A, rfl, hs⟩
  exact hlt.not_ge (Nat.le_of_dvd hpos (genericImage_dvd hs))

/-- A generic root forces the index of the subset resolvent to be a multiple
of the order of the generic image. -/
theorem Detects.dvd_of_generic_root {F R : Family k K} {z : Fin k → ℤ}
    {e : RootSpace (generic F) ≃ RootSpace (specialize F z)} {j : ℕ}
    (h : Detects e j R) {y : Functions k K} (hy : (generic R).IsRoot y) :
    (genericImage (generic F)).ncard ∣ j := by
  obtain ⟨A, ha, hs⟩ := h.1 y hy
  rw [← ha]
  exact genericImage_dvd hs

/-- Use any specialized orbit for the second root test. -/
theorem Detects.special_root_of_orbit {F R : Family k K} {z : Fin k → ℤ}
    {e : RootSpace (generic F) ≃ RootSpace (specialize F z)}
    (h : Detects e (specialImage e).ncard R) (x : Perm (RootSpace (generic F))) :
    ∃ y, (specialize R z).IsRoot y := by
  obtain ⟨hs, ha⟩ := ordering_orbit (specialActionHom e).range x
  exact h.2 _ ha hs

/-- The two conclusions of `resolvent_of_drop`, using divisibility on the
generic side and an orbit on the specialized side. -/
theorem resolvent_of_drop_by_dvd {F : Family k K} {z : Fin k → ℤ}
    (e : RootSpace (generic F) ≃ RootSpace (specialize F z))
    (hi : specialImage e ⊆ genericImage (generic F))
    (hd : ¬ SameAction (generic F) (specialize F z))
    {R : Family k K} (h : Detects e (specialImage e).ncard R) :
    (∀ y, ¬(generic R).IsRoot y) ∧ ∃ y, (specialize R z).IsRoot y := by
  have hlt := Set.ncard_lt_ncard (show specialImage e ⊂ genericImage (generic F) from
    ⟨hi, fun h' => hd (action_of_equal e (Set.Subset.antisymm h' hi))⟩)
  have hpos : 0 < (specialImage e).ncard :=
    (Set.ncard_pos).mpr ⟨1, (specialActionHom e).range.one_mem⟩
  exact ⟨fun _ hy => hlt.not_ge (Nat.le_of_dvd hpos (h.dvd_of_generic_root hy)),
    h.special_root_of_orbit 1⟩

end RPH
