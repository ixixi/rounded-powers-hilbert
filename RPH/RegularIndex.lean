module

public import RPH.RegularTest

@[expose] public section


/-! The equal-dimension endpoint of the Newton examples. -/
noncomputable section
open IntermediateField RPH.Coordinate RPH.Kummer
namespace RPH.GeometricField

theorem chart_index {L M B : Type} [Field L] [Field M] [Field B]
    [Algebra L M] [Algebra B M] {s n : ℕ} {a : Fin s → L} {x : Fin s → M}
    (h : Represents a n x) (hn : 0 < n) (e : L ≃+* B)
    (he : ∀ u : L, algebraMap B M (e u) = algebraMap L M u) :
    Module.finrank B M = n^s := by
  obtain ⟨b⟩ := chart_basis h hn
  have h' : Module.finrank L M = n^s :=
    (Module.finrank_eq_card_basis b).trans (Fintype.card_fin _)
  exact (Algebra.finrank_eq_of_equiv_equiv e
    (RingEquiv.refl M) (RingHom.ext he)).symm.trans h'

theorem range_index {K L M : Type} [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] {s n : ℕ} {a : Fin s → L} {x : Fin s → M}
    (φ : L →ₐ[K] M) (hn : 0 < n)
    (h : let _ : Algebra L M := φ.toRingHom.toAlgebra
         Represents a n x) :
    Module.finrank φ.fieldRange M = n^s := by
  let _ : Algebra L M := φ.toRingHom.toAlgebra
  exact chart_index h hn φ.equivFieldRange.toRingEquiv (fun _ => rfl)

theorem power_index (s : ℕ) {n : ℕ} (hn : 0 < n) :
    Module.finrank (upward hn (s := s)).fieldRange (F s) = n^s := by
  exact range_index (upward hn (s := s)) hn (a := parameters (unitsMap s))
    (x := @coord s) (power_represents s hn)

theorem power_field (s : ℕ) {n : ℕ} (hn : 0 < n) :
    adjoin ℂ (Set.range fun i : Fin s => coord i^n) = (upward hn (s := s)).fieldRange := by
  let φ : F s →ₐ[ℂ] F s := upward hn
  have he : φ ∘ coord = (fun i : Fin s => coord i^n) := funext (upward_var hn)
  rw [← he]
  apply le_antisymm
  · apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨coord i,rfl⟩
  rintro _ ⟨x,rfl⟩
  apply RPH.Coordinate.map_mem φ (@coord s) (x := x)
  exact contains_all (adjoin ℂ (Set.range (@coord s))) (fun i => subset_adjoin ℂ (Set.range (@coord s)) (Set.mem_range_self i)) x

theorem square_case :
    let T := adjoin ℂ ({coord (0 : Fin 1)^2} : Set (F 1))
    Module.finrank T (F 1) = 2 ∧ T ≠ ⊤ := by
  intro T
  have h : Module.finrank T (F 1) = 2 := by
    have he : Set.range (fun i : Fin 1 => coord i ^ 2) = {coord (0 : Fin 1) ^ 2} :=
      Set.range_unique
    unfold T
    rw [← he,power_field _ (by decide : 0 < 2),power_index,pow_one]
  refine ⟨h,fun he => ?_⟩
  rw [he,IntermediateField.finrank_top] at h
  contradiction

end RPH.GeometricField
